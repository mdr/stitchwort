-- A type and an interface with no instance for it.
namespace Shapes

type Shape = | Circle | Square

interface Area (a: Type) = { area: a → Nat }
