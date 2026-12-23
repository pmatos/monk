import VersoManual
import Koan.Execution.CallbackWorld
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Typed callback requests and grants" =>

:::moduleDocs (fingerprint := "13301368674704853918")
:::

:::readable Koan.CallbackWorld.Payload Koan.CallbackWorld.Request Koan.CallbackWorld.Returned Koan.CallbackWorld.Choice Koan.CallbackWorld.Phases Koan.CallbackWorld.Surface (fingerprint := "3441405122293201280")
A world response has typed values and ordered memory actions. A callback request also names a function. The return to its suspended invocation carries observable values and the units of escaped allocations. The dialect determines how a declaration call and its final answer appear to the observer.
:::

:::readable Koan.CallbackWorld.Permissions Koan.CallbackWorld.granted Koan.CallbackWorld.noCallback (fingerprint := "1552470388118224841")
A function is eligible when it is exported or its own function allocation in memory zero has escaped. Lookup uses the current module table. The declaration that names the call and accepts its operand types can promise that its callee never calls back; the result types the world is asked for do not select it, since a marked declaration's frame asks for fewer than it declares, and none for an `sret` result.
:::

:::readable Koan.CallbackWorld.resolve Koan.CallbackWorld.prepare (fingerprint := "17463663173062633411")
Apply the world’s allocations, stores and frees in order, then resolve returned values or callback arguments through the resulting handle table. A callback pointer must carry a handle for an allocation in the pointer’s named memory. The pointer retains its signed offset. A response can therefore allocate an object and immediately pass its pointer into Koan.
:::

:::readable Koan.CallBoundary.values Koan.CallbackWorld.event Koan.CallbackWorld.StepResult Koan.CallbackWorld.step Koan.CallbackWorld.respond (fingerprint := "13629280576079688963")
Before an initial request or a callback return, the values and the memory reachable from their pointers are exposed to the world. The world can complete the declaration or invoke a real function with its parameter types. An eligible request that violates the declaration’s promise records the attempted callback and ends in undefined behaviour. An invalid handle, argument or action supplies no relational execution.
:::
