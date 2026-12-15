#!/usr/bin/env python3
"""Download rate of one file, and of 16 files requested in parallel.

    ./throughput.py

Private network, the two nodes of bench.py. Prints one line per fetch.
"""
import concurrent.futures
import os
import time

import bench

MIB = 2**20


def main():
    nodes = [bench.start(bench.BINARY, "writer", (8180, 8181), ["--nat=extip:127.0.0.1"])]
    try:
        spr = bench.wait_api(bench.WRITER)
        nodes.append(
            bench.start(bench.BINARY, "reader", (8190, 8191), [f"--bootstrap-node={spr}", "--nat=extip:127.0.0.1"])
        )
        bench.wait_api(bench.READER)
        time.sleep(6)
        for size in (3, 30, 30, 30, 300):
            payload = os.urandom(size * MIB)
            cid, upload = bench.upload(payload)
            time.sleep(4)  # past the 3 s between two provider searches
            _, download, ok = bench.fetch(cid, payload, 600)
            print(
                f"{size} MiB: upload {upload:.2f} s ({size / upload:.0f} MiB/s), "
                f"fetch {download:.2f} s ({size / download:.1f} MiB/s), ok {ok}",
                flush=True,
            )

        files = [os.urandom(30 * MIB) for _ in range(16)]
        cids = [bench.upload(file)[0] for file in files]
        time.sleep(4)
        started = time.time()
        with concurrent.futures.ThreadPoolExecutor(16) as pool:
            results = list(pool.map(lambda index: bench.fetch(cids[index], files[index], 900), range(16)))
        total = time.time() - started
        times = sorted(lookup + download for lookup, download, ok in results)
        print(
            f"16 files of 30 MiB in parallel: {total:.1f} s, {16 * 30 / total:.1f} MiB/s in total, "
            f"ok {all(ok for _, _, ok in results)}"
        )
        print("each file done after (s):", " ".join(f"{value:.1f}" for value in times))
    finally:
        for node in nodes:
            node.terminate()
        for node in nodes:
            node.wait(timeout=20)


if __name__ == "__main__":
    main()
