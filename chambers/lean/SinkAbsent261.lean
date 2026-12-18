import RawRight261
import PositiveStrict261

/-! A strictly contracting return test rules out a cycle around a sink. -/
open Set
noncomputable section
namespace Chambers.Fence
open FourCycles
variable {c : Perko.Chart} {m : Plane}

theorem Strict.sink_absent (h : Strict c.field m) (hm : 0<m.2)
    (he : c.field.eval m=0) (ht : c.field.trace m<0) : ¬c.HasOrbit m := by
  intro H
  obtain ⟨a,b,ha,hab,hneg,hfix,hr⟩ := Perko.Chart.sink_disk he ht H
  let P := rayReturn c.field m
  let d := fun x : ℝ => x-P x
  have hd (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt d (1-deriv P x) x :=
    (hasDerivAt_id' x).sub (((hr x hx).regular he).1.differentiableAt.hasDerivAt)
  have hcross (x : ℝ) (hx : x ∈ Icc a b) (hh : d x=0) : 0 < deriv d x := by
    have hf : rayReturn c.field m x=x := (sub_eq_zero.mp hh).symm
    have hh := (hr x hx).hit
    rw [hf] at hh
    have hx' := ha.trans_le hx.1
    obtain ⟨L,hl,hs,_⟩ := Perko.Chart.hit_loop he hm hx' hh
    have hG : c.field.PeriodicOrbit (range L.z) := ⟨L.z,L.ode,L.moves,⟨L.T,L.pos,L.per⟩,rfl⟩
    have hP := Perko.Chart.ray_at he hm hx' hG hl hh
    rw [(hd x hx).deriv]
    exact sub_pos.mpr (h _ hs _ _ hP)
  have H := Excursion.upcross (f:=d) hab (fun x hx => (hd x hx).differentiableAt)
    hcross (sub_nonneg.mpr hneg.le)
  simp [d,P,rayReturn_eq (ha.trans hab) hfix] at H
end Chambers.Fence
