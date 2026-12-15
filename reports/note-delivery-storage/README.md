# Delivery messages on Logos Storage

Measurements, 2026-11-18 and 2026-11-19 with v0.5.3, 2026-12-14 with v0.6.1.

**Question.** A delivery message is 1208 bytes: the commitment of a note, then its ciphertext. If senders publish delivery messages on Logos Storage, should each be an object of its own, or should many be stored as one object?

**Result.**

- One object per message does not scale: a node keeps 500 provider records and a writer re-announces 500 keys, so only the 500 most recent objects of a writer resolve. Same on v0.5.3 and v0.6.1. Each object also takes 67 KB on disk.
- One object per batch has neither limit on a private network.
- v0.6.1 adds 4 s to every fetch of a node after its first one, whatever the size of the object, and serves the fetches one at a time (section 3).
- On the live test network, from two nodes behind the same NAT: with v0.5.3, 2 of 20 single messages were fetched and no batch. With v0.6.1, 15 of 16 single messages, both batches and the 4 parts were fetched, and a fetch takes 90 s or more because it waits for two provider lookups of 30 to 60 s each (section 4).
- The naming service of v0.6 resolves a label of a writer to its latest batch. A node keeps 500 name records; a label published after that is accepted and does not resolve (section 5).
- The v0.6.1 node is light: 23 to 31 MB of memory, no CPU when idle, 1.3 ms of CPU to store a message. Its time goes into waiting: a 300 MiB fetch takes 28 s and 4.8 s of CPU on the reader, and 10 small fetches take 36 s and 0.10 s of CPU (section 6).

## Setup

| | v0.5.3 | v0.6.1 |
| --- | --- | --- |
| Node | `logos-storage-nim` v0.5.3 (`56854f4`), prebuilt darwin-arm64 | `logos-storage-nim` v0.6.1 (`4fb2fec`), prebuilt darwin-arm64 |
| Networking | `nim-libp2p` v2.3.6 (`9281a6d`), vendored | `nim-libp2p` 2.5.0 (`ab8e5e6`), from `nimble.lock` |
| Private network | a writer and a reader on loopback, the reader bootstrapped from the writer, `--nat=extip:127.0.0.1` | the same |
| Live network | both nodes with `--network=logos.test`, 300 s warm-up, 60 s between upload and fetch | both nodes with one `--bootstrap-node` for each of the 6 records of `https://fleets.logos.co/logos-test/storage-network.json`, same waits |

Machine: Apple M3, 8 cores, home connection behind a NAT. Script: `bench.py`; one CSV row per fetch.

A fetch is the manifest request (`GET /data/{cid}/network/manifest`, retried until it answers), then the stream (`GET /data/{cid}/network/stream`), then a byte comparison. The manifest request has a client timeout of 30 s, so on the live network the manifest time is recorded in steps of 30 s.

## 1. Private network

| | v0.5.3 | v0.6.1 |
| --- | ---: | ---: |
| Upload, one message | 2.3 ms | 2.8 and 3.6 ms |
| Disk on the writer, one message | 67 197 B, 56 × the payload | 67 194 B |
| Fetch of one message, one after the other | 0.065 s (median) | 4.03 s (median); the first fetch of the node under 0.01 s |
| Fetch in parallel | 250 messages in 1.13 s, 16 at a time | 10 messages in 40 s, 4 or 16 at a time |
| Upload, one batch of 1000 messages (1.21 MB) | 0.02 s | 0.02 s |
| Disk on the writer, the batch | 1 263 496 B, 1.05 × the payload | 1 263 483 B |
| Fetch of the batch | 0.17 s | 4.12 s |
| The batch in 4 parts of 250 messages | | 16.2 s, 4.05 s per part |

A CID is 52 characters, 38 bytes.

Batch of 196 messages (236 768 B): v0.5.3, 0.07 s whole and 0.24 s as 4 parts of 49 messages (59 192 B each); v0.6.1, 4.04 s whole and 16.2 s as 4 parts.

## 2. The 500 most recent objects

v0.5.3, a first half of the objects fetched one after the other, from the oldest:

| Objects uploaded by the writer | Fetch of the oldest objects |
| ---: | --- |
| 200 | 100 of 100 |
| 500 | 250 of 250 |
| 750 | the first 5 attempted, all fail |
| 1000 | the first 5 attempted, all fail |
| 2000 | the first 5 attempted, all fail |

The script stops after 5 failed fetches and records the remaining objects as not fetched. The failure is `Failed to fetch manifest … after 10 attempts: Key doesn't exist`, about 27 s per attempt. A wait of 120 s between upload and fetch changes nothing. A batch uploaded after the single objects resolves every time.

A sample of the objects, fetched from the newest to the oldest:

| Version | Objects | Index of the object | Result |
| --- | ---: | --- | --- |
| v0.5.3 | 750 | 749, 740, 700, 650, 600, 550, 500, 450, 400, 350, 300, 250 | found in 0.01 s |
| v0.5.3 | 750 | 200, 100, 0 | not found |
| v0.6.1 | 500 | 499, 450, 400, … , 50, 0 (11 objects) | found |
| v0.6.1 | 750 | 749, 700, 650, … , 300, 250 (11 objects) | found |
| v0.6.1 | 750 | 200, 150, 100, 50, 0 | not found, 81 s each |

Cause, in the source:

- v0.5.3 resolves providers through the Kademlia of `nim-libp2p` (`storage/discovery.nim`, `d.kad.getProviders`) and builds it with `KadDHTConfig.new(addressPolicy = …)`, so the defaults of the library apply. v0.6.1 passes more arguments to `KadDHTConfig.new`, none of them a capacity.
- `libp2p/protocols/kademlia/types.nim` at `9281a6d` and at `ab8e5e6`: `DefaultProviderRecordCapacity = 500`, `DefaultProvidedKeyCapacity = 500`, `DefaultProviderExpirationInterval = 48.hours`, `DefaultRepublishInterval = 10.minutes`.
- Only the manifest CID of an object is announced (`storage/blockexchange/engine/advertiser.nim`).

## 3. The 4 s of v0.6.1

On the private network the first fetch of the reader takes less than 10 ms. Every later one takes 4.03 s, for a message, a part or a batch of 1000 messages. Fetches requested in parallel complete 4 s apart.

Reader log at trace level, four lines per fetch (`logs/private-v061-trace-reader.txt`): the stream is requested, the search for providers starts 4.00 s later, and the block is sent 20 ms after that.

In the source of v0.6.1:

- `storage/blockexchange/engine/engine.nim`: `DiscoveryRateLimit = 3.seconds`. `searchForNewPeers` keeps one `lastDiscRequest` for the whole engine and returns without searching when the previous search of any download is less than 3 s old.
- `storage/blockexchange/engine/downloadmanager.nim`: `DefaultRetryInterval = 2.seconds`. A download that has no peer for its range waits that long and tries again.

Reading of the source, not traced step by step: a download that starts within 3 s of the previous search waits two retries before its own search runs, which matches the 4.00 s. The reader is connected to the writer during the whole run.

## 4. Live test network

Both nodes on one machine, behind the same NAT.

| Run | Version | Single messages | Batch of 196 messages | Same batch in 4 parts |
| --- | --- | --- | --- | --- |
| 1, default options | v0.5.3 | 2 of 12 fetched (4.4 s and 4.8 s); manifest found in 1 to 4 s for all 12 | manifest in 0.9 s, stream fails | 0 of 4 |
| 2, `--max-peers=16` | v0.5.3 | 0 of 8, manifest not found in 120 s | fails | 0 of 4 |
| 3, default options | v0.6.1 | 12 of 12; manifest within 60 s, stream 30 to 56 s (median 37 s) | fetched; manifest within 60 s, stream 30.5 s | 4 of 4; stream 30 to 32 s each |
| 4, default options, trace log | v0.6.1 | 3 of 4; manifest within 60, 60 and 150 s, the fourth not found in 180 s | 4 messages: manifest within 120 s, stream 37 s | |

Run 1, reader log: `Exception in blockexc read loop` 182 times (`Stream Closed!` 180, `Stream Reset!` 2), `Unable to get send connection` 94, `Direct lookup failed` 49, `Block retries exhausted` 10. The nodes advertise relay addresses only.

Run 2, reader log: no relay address.

Run 3: both nodes create a UPnP port mapping, are `NotReachable` for AutoNAT for the first 24 minutes and advertise relay addresses during that time. 6 fetches requested in parallel complete in 115 s.

Run 4, reader log (`logs/live-v061-2-reader-trace.txt`): after the stream is requested the download waits for the provider search, 45.7 s, 40.9 s and 30.7 s for the three single messages, and the block arrives 1.9 to 2.3 s after a provider is known. One block request failed with `Read loop exited` and succeeded 30 s later. The manifest that was not found: `Direct lookup failed … Timeout exceeded!` 4 times; `LookupTimeout = 1.minutes` in `storage/discovery.nim`.

Not established: whether the blocks of runs 3 and 4 travelled over a relay or over a hole-punched connection. The 236 768 B batch of run 3 was fetched; in run 1 its stream failed.

## 5. Naming service

v0.6 has a naming service: a node publishes a signed record that binds a label to a CID (`POST /names?label=…&cid=…`), and any node resolves it from the publisher's peer id and the label (`GET /names/{peerId}/{label}`). Private network, v0.6.1, `naming.py`:

| | |
| --- | --- |
| Publish a label | 4 ms |
| Resolve it on the reader | 2 ms |
| Move the label to a new batch, 3 times | the reader gets the new CID at once |
| 600 labels of one writer, one after the other | all 600 accepted; of the 26 labels sampled, 0 to 490 resolve and 500 to 599 return `404 The DHT doesn't have a name record for the name`, also 30 s later |

- Without `seqnum` the node takes the time in seconds, and a second record for the same label in the same second is refused: `The seqnum … is already used by the stored name record with another CID`.
- `libp2p/protocols/kademlia/types.nim` at `ab8e5e6`: `DefaultMaxLocalRecords = 500`, "upper bound on locally stored value records". The writer had published 601 labels.
- Records expire after 24 hours (`KadRecordRetention`) and the publisher republishes every 4 hours (`RepublishInterval`), both in the source, not measured.

## 6. Download rate, CPU and memory

Private network, v0.6.1, `throughput.py` and `footprint.py`.

| File | Upload | Fetch | Fetch rate |
| ---: | ---: | ---: | ---: |
| 3 MiB | 0.03 s | 0.28 s | 10.8 MiB/s |
| 30 MiB, 3 times | 0.19 to 0.20 s | 2.79 to 2.80 s | 10.7 to 10.8 MiB/s |
| 300 MiB | 1.87 s, 160 MiB/s | 28.2 s | 10.7 MiB/s |
| 16 files of 30 MiB, requested in parallel | | 62.9 s | 7.6 MiB/s in total |

The 16 files complete 4 s apart, the first after 2.8 s and the last after 62.9 s (section 3). 10.8 MiB/s is 90 Mbit/s.

| | Wall clock | CPU, writer | CPU, reader |
| --- | ---: | ---: | ---: |
| Idle for 60 s, nothing stored | 60 s | 0.00 s | 0.01 s |
| Upload of 300 MiB | 1.83 s | 1.82 s | |
| Fetch of 300 MiB | 28.2 s | 2.82 s | 4.82 s |
| Upload of 400 messages | 0.68 s | 0.52 s, 1.3 ms each | 0.08 s |
| Fetch of 10 messages | 36.3 s | 0.05 s | 0.10 s |
| Idle for 60 s, 401 objects stored | 60 s | 0.00 s | 0.01 s |

- Resident memory stays between 23 and 31 MB on each node during the whole run. The binary is 24.7 MB.
- CPU time is read with `ps`, in steps of 0.01 s.
- The reader uses its CPU for 17% of the 300 MiB fetch and for 0.3% of the 10 small fetches. The rest is waiting.
- Not established: what bounds one fetch at 10.8 MiB/s. In the source a batch is 128 KiB (`TargetBatchBytes`, `storage/blockexchange/protocol/constants.nim`) and the download loop sleeps 10 ms when the selected peer is at capacity (`engine.nim`); 128 KiB every 10 ms is 12.5 MiB/s.

## 7. Cost for a recipient

A recipient cannot tell its messages from the others, so it reads every message of a period and tries each with each of its keys. Opening one message takes 200 µs on the same machine (`note-encryption` benchmark, node PR 4153).

| Messages in the period | Download | Trial decryption, 1 key | Trial decryption, 20 keys |
| ---: | ---: | ---: | ---: |
| 10 000 | 12 MB | 2 s | 40 s |
| 1 000 000 | 1.2 GB | 200 s | 67 min |

One core. Each address of a wallet has its own encryption key; 20 is an example, the wallet standard sets no number of addresses.

## Not measured

- A reader or a writer with a public address.
- More than two nodes on the private network. Provider records and name records then spread over several nodes, each with the same bound.
- How long an object stays available when no node re-announces it. Provider records expire after 48 hours; blocks have a TTL of 30 days (`DefaultBlockTtl`).
- Batches above 2.4 MB.
- Why a provider lookup takes 30 to 60 s on the live network.
- The bytes on the wire, for one object and for an idle node.
- CPU and memory of a node on the live network.

## Files

| File | Content |
| --- | --- |
| `bench.py` | the script; `--v05` for the command line of v0.5.3 |
| `limit.py` | section 2, the sample from the newest to the oldest |
| `naming.py`, `naming-v061.out` | section 5 |
| `throughput.py`, `throughput-v061.out`, `footprint.py`, `footprint-v061.out` | section 6 |
| `results-private-{200,500,1000,2000}.csv` | sections 1 and 2, v0.5.3 |
| `results-private-1000-settle120.csv` | section 2, with the 120 s wait, v0.5.3 |
| (none) | section 2, v0.5.3, 750 objects from the newest to the oldest: run by hand with the functions of `bench.py`, output copied into the table |
| `results-private-parts.csv` | section 1, the batch in parts, v0.5.3 |
| `results-v061-private-batch{1000,196}.csv`, `private-v061-batch{1000,196}.out` | sections 1 and 3, v0.6.1 |
| `results-v061-limit.csv` | section 2, v0.6.1 |
| `results-logos-test-{1,2}.csv`, `live-run-{1,2}.out` | section 4, runs 1 and 2 |
| `results-v061-logos-test-{1,2}.csv`, `live-v061-run-{1,2}.out` | section 4, runs 3 and 4 |
| `logs/` | node logs of the live runs and the two trace excerpts; in the v0.6.1 logs the public address of the machine and the signed peer records are removed |

## Reproduce

v0.6.1, with the 6 signed peer records of the fleet file in `sprs.txt`, one per line:

```
./bench.py --network private --messages 20 --parallel 4 --batch-messages 1000 --part-messages 250 --lookup-timeout 180
./bench.py --network private --messages 20 --batch-messages 196 --part-messages 49 --lookup-timeout 180
./limit.py 500 750
./naming.py 600
./throughput.py
./footprint.py
./bench.py --network logos.test --bootstrap sprs.txt --messages 12 --parallel 6 --batch-messages 196 --part-messages 49 --warmup 300 --settle 60 --lookup-timeout 180
```

v0.5.3:

```
./bench.py --v05 --binary ../pseudo-da-storage/bin/logos-storage-darwin-arm64-v0.5.3 --network private --messages 200
./bench.py --v05 --binary ../pseudo-da-storage/bin/logos-storage-darwin-arm64-v0.5.3 --network private --messages 1000
./bench.py --v05 --binary ../pseudo-da-storage/bin/logos-storage-darwin-arm64-v0.5.3 --network private --messages 20 --batch-messages 196 --part-messages 49
./bench.py --v05 --binary ../pseudo-da-storage/bin/logos-storage-darwin-arm64-v0.5.3 --network logos.test --messages 12 --parallel 6 --batch-messages 196 --part-messages 49 --warmup 300 --settle 60 --lookup-timeout 180
```

The binaries are not in the repository. `bench.py` expects the prebuilt v0.6.1 of `logos-storage-nim` at `../pseudo-da-storage/bin/logos-storage-darwin-arm64-v0.6.1`.
