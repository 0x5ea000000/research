#!/usr/bin/env python3
"""Naming service of v0.6: a label of the writer that points to its latest batch.

    ./naming.py 600

Private network, the two nodes of bench.py. The writer publishes one label and moves it three times,
then publishes N labels, one per object; the reader resolves them by the writer's peer id and the label.
"""
import os
import sys
import time
import urllib.error
import urllib.parse

import bench


def resolve(peer, label):
    started = time.time()
    try:
        status, body = bench.http("GET", f"{bench.READER}/names/{peer}/{urllib.parse.quote(label, safe='')}", timeout=120)
        return time.time() - started, body.decode().strip()
    except urllib.error.HTTPError as error:
        return time.time() - started, f"HTTP {error.code} {error.read().decode()[:120]}"
    except (urllib.error.URLError, ConnectionError, OSError) as error:
        return time.time() - started, f"error {error}"


def publish(label, cid, seqnum=0):
    started = time.time()
    try:
        # Without a seqnum the node takes the time in seconds, and refuses a second record in the same second.
        query = urllib.parse.urlencode({"label": label, "cid": cid, "seqnum": seqnum})
        status, body = bench.http("POST", f"{bench.WRITER}/names?{query}", data=b"", timeout=120)
        return time.time() - started, body.decode().strip()
    except urllib.error.HTTPError as error:
        return time.time() - started, f"HTTP {error.code} {error.read().decode()[:160]}"


def main():
    count = int(sys.argv[1])
    nodes = [bench.start(bench.BINARY, "writer", (8180, 8181), ["--nat=extip:127.0.0.1"])]
    try:
        spr = bench.wait_api(bench.WRITER)
        nodes.append(bench.start(bench.BINARY, "reader", (8190, 8191), [f"--bootstrap-node={spr}", "--nat=extip:127.0.0.1"]))
        bench.wait_api(bench.READER)
        time.sleep(6)
        peer = bench.http("GET", f"{bench.WRITER}/peerid", headers={"Accept": "text/plain"})[1].decode().strip()
        print("writer peer id", peer)

        for round_ in range(3):
            batch = os.urandom(1000 * bench.MESSAGE)
            cid, _ = bench.upload(batch)
            took, key = publish("latest", cid, int(time.time()) + round_)
            print(f"round {round_}: publish {took:.3f} s -> {key[:90]}")
            for wait in (0, 1, 5):
                time.sleep(wait)
                took, got = resolve(peer, "latest")
                print(f"  resolve after {wait} s more: {took:.3f} s, current {got == cid}, {got[:70]}")
                if got == cid:
                    break
            lookup, download, ok = bench.fetch(cid, batch, 60)
            print(f"  fetch of the batch: lookup {lookup:.3f} s, download {download}, ok {ok}")

        cids = []
        started = time.time()
        failed = 0
        for index in range(count):
            cid, _ = bench.upload(os.urandom(bench.MESSAGE))
            cids.append(cid)
            took, key = publish(f"batch-{index}", cid)
            if key.startswith("HTTP"):
                failed += 1
                if failed <= 3:
                    print("publish failed", index, key)
        print(f"{count} labels published in {time.time() - started:.1f} s, {failed} failed")
        missing = []
        for index in sorted({0, count - 1, *range(0, count, 50), *range(max(0, count - 160), count, 10)}, reverse=True):
            took, got = resolve(peer, f"batch-{index}")
            if got != cids[index]:
                missing.append(index)
            print(f"label batch-{index}: {took:.3f} s, correct {got == cids[index]}{'' if got == cids[index] else ', ' + got[:80]}", flush=True)
        time.sleep(30)
        still = [index for index in missing if resolve(peer, f"batch-{index}")[1] != cids[index]]
        print(f"after 30 s more: {len(still)} of {len(missing)} still do not resolve")
    finally:
        for node in nodes:
            node.terminate()
        for node in nodes:
            node.wait(timeout=20)


if __name__ == "__main__":
    main()
