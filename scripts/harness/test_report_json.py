"""The Python versions supported by the project can read the same callback schedule."""

import json
import unittest

import report_json
from ends import End
from tools import one_json_line


class Reports(unittest.TestCase):
    def test_deep_reports_from_independent_runs_remain_distinguishable(self):
        depth = 2000

        def wire(n):
            return '{"trace":' + ('[{"inner":' * depth) + str(n) + ("}]" * depth) + "}"

        def end(n):
            return End(tuple(one_json_line(wire(n))["trace"]))

        self.assertEqual(len({end(7), end(7), end(9)}), 2)
        self.assertIsNone(one_json_line(wire(7)[:-1]))

    def test_nested_decoder_agrees_with_scalar_and_container_grammar(self):
        for text in ["{}", "null", " [true,{},-1.2e+3] ", '{"x": [1], "x":"[\\""}']:
            self.assertEqual(report_json.nested_value(text), json.loads(text))
        for text in ["[1,]", "[1}", '{"x" 1}', '{"y": }', "0[]", '{"x":0,}', "["]:
            with self.assertRaises(json.JSONDecodeError):
                report_json.nested_value(text)
