"""What monk needs from the system: `libc`, every call into the C library
that monk makes, shared by the driver, `monk`, and the backend,
`monk_x86_64`, so that the backend imports no part of the driver.
"""
