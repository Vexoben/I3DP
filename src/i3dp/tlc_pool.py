"""TLC process pool for concurrent execution with resource control.

This module provides a thread-safe process pool for executing TLC commands
concurrently while limiting resource usage to prevent OOM errors.
"""

import logging
import threading
from concurrent.futures import Future, ThreadPoolExecutor
from typing import Any, Callable


class TLCProcessPool:
    """Managed pool for TLC process execution with concurrency control.

    Since TLC does not support persistent REPL mode, this pool manages
    concurrent execution of independent TLC invocations using a thread pool
    with a semaphore to limit the maximum number of simultaneous TLC processes.

    This prevents memory exhaustion while enabling parallelization of
    independent TLC queries (e.g., IC3 sampling runs).
    """

    def __init__(self, max_workers: int = 4):
        """Initialize the TLC process pool.

        Args:
            max_workers: Maximum number of concurrent TLC processes.
        """
        self.max_workers = max_workers
        self.semaphore = threading.Semaphore(max_workers)
        self.executor = ThreadPoolExecutor(max_workers=max_workers)
        self._shutdown = False
        logging.info("TLC process pool initialized with max_workers=%d", max_workers)

    def submit(self, func: Callable[..., Any], *args: Any, **kwargs: Any) -> Future:
        """Submit a TLC task for execution with concurrency control.

        Args:
            func: Callable to execute (typically a TLC wrapper function).
            *args: Positional arguments for func.
            **kwargs: Keyword arguments for func.

        Returns:
            Future object representing the pending execution.
        """
        if self._shutdown:
            raise RuntimeError("Cannot submit to a shutdown pool")

        def wrapped() -> Any:
            with self.semaphore:
                return func(*args, **kwargs)

        return self.executor.submit(wrapped)

    def shutdown(self, wait: bool = True) -> None:
        """Shutdown the process pool.

        Args:
            wait: If True, wait for all pending tasks to complete.
        """
        if self._shutdown:
            return
        self._shutdown = True
        self.executor.shutdown(wait=wait)
        logging.info("TLC process pool shutdown complete")

    def __enter__(self):
        return self

    def __exit__(self, _exc_type, _exc_val, _exc_tb):  # noqa: ANN001
        self.shutdown(wait=True)
        return False
