#!/usr/bin/env python3
"""How many objects of one writer resolve: upload N single messages, fetch a sample of them.

    ./limit.py 500 750 1000

Private network, the two nodes of bench.py. Writes results-limit.csv, one row per fetch.
"""
import csv
import os
import sys
import time

import bench


def main():
    rows = []
    for count in map(int, sys.argv[1:]):
        nodes = [bench.start(bench.BINARY, "writer", (8180, 8181), ["--nat=extip:127.0.0.1"])]
        try:
            spr = bench.wait_api(bench.WRITER)
            nodes.append(
                bench.start(bench.BINARY, "reader", (8190, 8191), [f"--bootstrap-node={spr}", "--nat=extip:127.0.0.1"])
            )
            bench.wait_api(bench.READER)
            time.sleep(6)
            messages = [os.urandom(bench.MESSAGE) for _ in range(count)]
            cids = [bench.upload(message)[0] for message in messages]
            # From the newest to the oldest, every 50th object and the two ends.
            sample = sorted({count - 1, 0, *range(0, count, 50)}, reverse=True)
            for index in sample:
                lookup, download, ok = bench.fetch(cids[index], messages[index], 60)
                rows.append([count, index, lookup, download, ok])
                print(count, index, f"{lookup:.2f}", download if download is None else f"{download:.2f}", ok, flush=True)
        finally:
            for node in nodes:
                node.terminate()
            for node in nodes:
                node.wait(timeout=20)
    with open(bench.HERE / "results-limit.csv", "w", newline="") as file:
        writer = csv.writer(file)
        writer.writerow(["objects", "index", "lookup_s", "download_s", "ok"])
        writer.writerows(rows)


if __name__ == "__main__":
    main()
