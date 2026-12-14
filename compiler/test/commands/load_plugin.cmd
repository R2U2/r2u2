print_stats "count before load: %examplecount\n"
load_plugin plugins/example_plugin.py
load_plugin plugins/example_plugin.py
example_plugin_hello world
example_plugin_hello again
print_stats "count: %examplecount\n"
load_plugin plugins/missing_plugin.py
