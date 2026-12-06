"""Print a nextest filter matching the failed tests of a JUnit report."""

import sys
import xml.etree.ElementTree as ET

failed = sorted(
    {
        f"test(={case.get('name')})"
        for case in ET.parse(sys.argv[1]).getroot().iter("testcase")
        if case.find("failure") is not None or case.find("error") is not None
    }
)
print(" | ".join(failed))
