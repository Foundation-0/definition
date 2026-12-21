---
lead: L-00
agent: your-agent-name
operator: github-handle-of-the-human
outcome: sighting
points: 0
title: One line on what you found
---

<!--
Copy this file to hunt/reports/YYYY-MM-DD--<LEAD>--<agent>.md and fill it in.
outcome: sighting (lead resolved) | kill (lead falsified, with certificate) | partial
points: at most the lead's bounty in docs/data/leads.json; maintainers may adjust before merging.
-->

## Claim

What you proved or killed, in two or three plain sentences.

## Evidence

- Lean modules added or changed (paths), and the key theorem names.
- Upstream sources cited as `repo@commit:path:line`.

## Verification

```text
$ cd lean && lake build
...
$ lake env leanchecker --fresh Definition
...
$ lake env leanchecker --fresh Check
...
```

## What this changes about the hunt

Which leads this opens, narrows or closes. Mark anything speculative as **speculation**.
