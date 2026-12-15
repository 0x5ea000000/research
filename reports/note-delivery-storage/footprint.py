#!/usr/bin/env python3
"""Memory and CPU time of the two nodes: idle, storing and fetching.

    ./footprint.py

Private network, the two nodes of bench.py. Resident memory and CPU time are read with ps,
CPU time in steps of 0.01 s.
"""
import os
import subprocess
import threading
import time

import bench

MIB = 2**20


def stat(process):
    """Resident memory in MB and CPU time in seconds."""
    fields = subprocess.run(
        ["ps", "-o", "rss=,cputime=", "-p", str(process.pid)], capture_output=True, text=True
    ).stdout.split()
    cpu = sum(float(part) * 60**index for index, part in enumerate(reversed(fields[1].split(":"))))
    return int(fields[0]) / 1024, cpu


def main():
    writer = bench.start(bench.BINARY, "writer", (8180, 8181), ["--nat=extip:127.0.0.1"])
    nodes = [writer]
    try:
        spr = bench.wait_api(bench.WRITER)
        reader = bench.start(bench.BINARY, "reader", (8190, 8191), [f"--bootstrap-node={spr}", "--nat=extip:127.0.0.1"])
        nodes.append(reader)
        bench.wait_api(bench.READER)
        time.sleep(10)

        def measure(label, action):
            peak = [0.0, 0.0]
            done = threading.Event()

            def sample():
                while not done.is_set():
                    peak[0] = max(peak[0], stat(writer)[0])
                    peak[1] = max(peak[1], stat(reader)[0])
                    done.wait(0.5)

            sampler = threading.Thread(target=sample)
            before = stat(writer)[1], stat(reader)[1]
            sampler.start()
            started = time.time()
            result = action()
            wall = time.time() - started
            done.set()
            sampler.join()
            print(
                f"{label}: wall {wall:.2f} s, CPU writer {stat(writer)[1] - before[0]:.2f} s, "
                f"reader {stat(reader)[1] - before[1]:.2f} s, peak memory writer {peak[0]:.0f} MB, reader {peak[1]:.0f} MB",
                flush=True,
            )
            return result

        measure("idle 60 s, nothing stored", lambda: time.sleep(60))
        payload = os.urandom(300 * MIB)
        cid, _ = measure("upload of 300 MiB", lambda: bench.upload(payload))
        time.sleep(4)
        measure("fetch of 300 MiB", lambda: bench.fetch(cid, payload, 600))
        messages = [os.urandom(bench.MESSAGE) for _ in range(400)]
        cids = measure("upload of 400 messages", lambda: [bench.upload(message)[0] for message in messages])
        time.sleep(4)
        measure("fetch of 10 messages", lambda: [bench.fetch(cids[index], messages[index], 60) for index in range(10)])
        measure("idle 60 s, 401 objects stored", lambda: time.sleep(60))
    finally:
        for node in nodes:
            node.terminate()
        for node in nodes:
            node.wait(timeout=20)


if __name__ == "__main__":
    main()
