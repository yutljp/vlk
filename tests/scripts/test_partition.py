"""Print the nextest filter of one partition of the tests.

    test_partition.py INDEX COUNT [TABLE]
    test_partition.py --seconds JUNIT
    test_partition.py --table SECONDS...

INDEX counts from 1. The tests listed in tests/test_seconds.tsv, and the rest
of each test binary it lists with `*`, go largest first to the partition with
the least seconds so far. The last partition also runs everything the table
does not list, so a new test runs before it is listed.

--seconds prints the seconds each test of a JUnit report took; --table prints
the table from such lists, the `test-seconds-N` artifacts of a CI run.
"""

import collections
import pathlib
import sys
import xml.etree.ElementTree as ET

# A test this long is listed by itself; shorter ones add to their binary's rest.
LISTED_SECONDS = 20
# The rest of a binary is listed from this many seconds.
REST_SECONDS = 10


def seconds(report):
    cases = ET.parse(report).getroot().iter("testcase")
    rows = {
        f"{case.get('classname')} {case.get('name')}": case.get("time")
        for case in cases
    }
    return "\n".join(
        ["test\tseconds", *(f"{test}\t{took}" for test, took in sorted(rows.items()))]
    )


def table(lists):
    took = {}
    for path in lists:
        for binary, name, seconds in read(path):
            took[(binary, name)] = max(took.get((binary, name), 0), seconds)
    rest = collections.Counter()
    rows = {}
    for (binary, name), seconds in took.items():
        if seconds >= LISTED_SECONDS:
            rows[f"{binary} {name}"] = seconds
        else:
            rest[binary] += seconds
    rows.update(
        {
            f"{binary} *": seconds
            for binary, seconds in rest.items()
            if seconds >= REST_SECONDS
        }
    )
    return "\n".join(
        [
            "test\tseconds",
            *(f"{test}\t{round(seconds)}" for test, seconds in sorted(rows.items())),
        ]
    )


def read(path):
    rows = []
    for line in pathlib.Path(path).read_text().splitlines()[1:]:
        test, seconds = line.split("\t")
        binary, name = test.split(" ", 1)
        rows.append((binary, name, float(seconds)))
    return rows


def partitions(rows, count):
    """The rows of each partition, and its seconds."""
    parts = [[] for _ in range(count)]
    loads = [0.0] * count
    for row in sorted(rows, key=lambda row: (-row[2], row[0], row[1])):
        least = loads.index(min(loads))
        parts[least].append(row)
        loads[least] += row[2]
    return parts, loads


def expression(rows, part):
    listed = {}
    for binary, name, _ in rows:
        if name != "*":
            listed.setdefault(binary, []).append(name)
    terms = []
    for binary, name, _ in sorted(part):
        if name != "*":
            terms.append(f"(binary_id({binary}) & test(={name}))")
        elif binary in listed:
            names = " | ".join(f"test(={name})" for name in sorted(listed[binary]))
            terms.append(f"(binary_id({binary}) & not ({names}))")
        else:
            terms.append(f"binary_id({binary})")
    return " | ".join(terms)


def main():
    if sys.argv[1] == "--seconds":
        print(seconds(sys.argv[2]))
        return
    if sys.argv[1] == "--table":
        print(table(sys.argv[2:]))
        return
    index, count = int(sys.argv[1]), int(sys.argv[2])
    rows = read(sys.argv[3] if len(sys.argv) > 3 else "tests/test_seconds.tsv")
    parts, _ = partitions(rows, count)
    if index < count:
        print(expression(rows, parts[index - 1]))
    else:
        others = " | ".join(expression(rows, part) for part in parts[:-1] if part)
        print(f"not ({others})" if others else "all()")


if __name__ == "__main__":
    main()
