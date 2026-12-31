# Formalizing Quantum Circuits in Lean

## Folder Structure

```text
QuantumLeap/
├── Vendor/
│   └── PR689/                      quantum foundations from CsLib PR #689
│       ├── Register.lean           finite quantum basis
│       │   └── Qubits n
│       ├── State.lean              unit-norm states and kets
│       ├── Gate.lean               unitary gate matrices
│       └── LICENSE                 Apache 2.0
│
├── Model/                          quantum circuit and query model extensions
│   ├── QM.lean                     AST monad and semantics
│   │   ├── QM R α                  `FreeM` monad and construction helpers
│   │   │   ├── gate G
│   │   │   ├── measure
│   │   │   ├── query
│   │   │   └── iterate k p
│   │   └── run O p ψ               evaluate a QM program to get a PMF distribution of its executions
│   ├── GateComplexity.lean         worst-case complexity and cost models
│   │   ├── GateCost                base cost model
│   │   ├── UnitElementaryCost      unit cost of elementary gates
│   │   └── AllToAllConnectivity    place gates on any wire at no cost
│   ├── QueryComplexity.lean        worst-case complexity
│   ├── Measurement.lean            born rule
│   ├── Tensor.lean                 tensor products of states and gates
│   ├── GateBuilders.lean           building gates from smaller gates
│   ├── GenericGates.lean           abstract gates
│   ├── ElementaryGates.lean        common elementary gates
│   ├── CompositeGates.lean         explicit multi-qubit gate constructions
│   └── Oracle.lean                 oracle gates
│
└── Grover/                         showcase formalization of Grover
    ├── Defs.lean                   Grover formalization
    └── Theorems.lean               correctness complexity theorems
```
