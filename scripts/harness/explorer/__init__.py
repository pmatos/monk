"""A local web app for writing koan and seeing what the tools make of it.

It shows what `monk` and `koan-ref` report and has no semantics of its own
(docs/decisions/testing-and-harness-explorer.md#the-koan-explorer). Its modules live
under the harness so that they can share the harness's process mechanics
and its judgement of a native run.
"""
