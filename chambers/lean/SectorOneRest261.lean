import SectorThirteen261
import RichRow261
import DuplexReduce261
/-! One residual class of secant paths suffices
for the one-direction count. -/
namespace Chambers.OneOrbit.Plus
open Chambers.Affine
open SecWeak (Row)
theorem opposite : Opposite := fun _ _ hx hy hs ht=>Twin.Branch.Mixed.same hx hs hy ht
theorem enough (h : Equal) : countOne 1=13:=thirteen opposite h
def Closes := ∀(x : Row) (a : Twin.Pair) (e : ℝ),Twin.Branch.Survivor a e →
    JoinedIn U (reflect x) (a.form e) → ConnectedComponents.mk x∈Twin.Branch.covered
theorem residual (h : Closes) : Equal := by
  rintro _ ⟨x,hx,hs,rfl⟩
  rcases Twin.Branch.exhaust hx hs with ⟨b,hb⟩|⟨a,e,ha,hj⟩
  · exact ⟨b,x,hb,rfl⟩
  exact h x a e ha hj
theorem of_survivors (h : Closes) : countOne 1=13:=enough (residual h)
end Chambers.OneOrbit.Plus
