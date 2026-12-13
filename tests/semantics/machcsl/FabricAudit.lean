import MachCSL.Dev.Fabric

/-! Audit for xv6iris 5cb9df992c45829f6210b3e4176962d7b7a4c408.
    Only the device fabric is in scope. No CPU reachability claim. -/
namespace MachCSL.FabricAudit

def edge : PAddr := 0x100011ff

theorem boundary :
    devDecode edge = some (.virtio, 511) ∧
    devDecode (edge + 1) = none ∧
    devAddr edge = true ∧ devAddr (edge + 1) = true := by decide

theorem narrowRead (ds : DevStates) :
    devRead ds edge 2 = some (0, ds.set .virtio (ds.st .virtio)) := by rfl

theorem narrowWrite (ds : DevStates) (w : BitVec 16) :
    devWrite ds edge 2 w = some (ds.set .virtio (ds.st .virtio)) := by rfl

/-- Hardware-facing contract for the currently supported widths.
    Independent of the actual device register's access permissions. -/
def size : DevId → Nat
  | .uart _ => uartSize
  | .plic => plicSize
  | .virtio => Virtio.windowSize

private theorem branches {α : Type} (p : Prop) [Decidable p] (x y z : α) :
    (if p then x else y) = z ↔ (p ∧ x = z) ∨ (¬p ∧ y = z) := by
  by_cases h : p <;> simp [h]

theorem alignedFits (p : PAddr) (d : DevId) (off n : Nat)
    (dec : devDecode p = some (d, off))
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) (align : p.toNat % n = 0) :
    off + n ≤ size d := by
  unfold devDecode at dec
  simp only [branches, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at dec
  rcases dec with ⟨h, rfl, rfl⟩ | ⟨_, ⟨h, rfl, rfl⟩ | ⟨_, ⟨h, rfl, rfl⟩ | ⟨_, ⟨h, rfl, rfl⟩ | ⟨_, hf⟩⟩⟩⟩
  all_goals try contradiction
  all_goals
    simp only [size, uartBase, uartSize, plicBase, plicSize, Virtio.base, Virtio.windowSize] at *
    rcases width with rfl | rfl | rfl | rfl <;> omega
#print axioms boundary
#print axioms narrowRead
#print axioms narrowWrite
#print axioms alignedFits
end MachCSL.FabricAudit
