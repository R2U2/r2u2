"""Minimal c2po plugin used by commands/load_plugin.cmd."""
from c2po import command, stats

stats.register_stat("examplecount", "example_plugin_count", 0)


def example_plugin_hello(program, context, options):
    print(f"hello, {options['name']}")
    count = context.stats.get_stat("example_plugin_count")
    context.stats.set_stat("example_plugin_count", count + 1)
    return command.ReturnCode.SUCCESS


command.CommandRegistry.register(
    command.Command(
        name="example_plugin_hello",
        description="Print a greeting and count calls (test plugin)",
        options=[
            {
                "name": "name",
                "description": "Who to greet",
                "required": True,
                "type": str,
                "default": None,
                "choices": None,
            }
        ],
        func=example_plugin_hello,
        guards=[],
    )
)
