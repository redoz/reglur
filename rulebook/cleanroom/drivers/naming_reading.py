"""First reading of the 336-entry edition: assume scopes in availableMethods order.

Within each scope try names left to right, checking each immediately.
"""
predictions = {
    "type_method": "bad-type", "method_field": "bad-method", "field_input": "bad-input",
    "type_reserve": "Driver", "method_reserve": "limit", "empty_type": "bad-type",
    "empty_field": "no actions", "field_order": "bad-z", "case_field": "bad-field",
    "case_collision": "LoadBatch", "field_collision": "load_batch",
    "method_collision": "load_batch", "input_collision": "load_batch",
    "input_observer": "bad-observer", "input_method": "bad-method",
    "reserve_collision": "limit", "observer_collision": "load_batch",
}
