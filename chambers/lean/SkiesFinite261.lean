import SkiesNearby261

/-! The finite saddle network is bounded and anchored at the
western mark. The ordinary radial perturbation suffices there. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies
open Chambers.Affine Wheel Chart
open Offset (Raw)

theorem raw_safe {b : Raw} {p q r : Plane} (h : Three b.make p q r)
    (hs : SimpleZeros b.make) (hi : ¬badInfinity b.make) (ht : tr b.make p<0)
    (hp : Node.Focus (jac b.make p)) (hy : 0 < p.2) (hm : Tests.Present (field b.make) p) :
    Safe b.make p := by
  have hz : vel b.make p=0 := h.first.1
  have hf := Tests.back hz hy
  have hc : act Id2 p+ -p=0 := by rw [act_id,add_neg_cancel]
  have hun : Three (Tests.unpack (Tests.recenter b p)).make (Tests.shift (Tests.recenter b p)) q r := by
    rw [Tests.pack hz,show Tests.shift (Tests.recenter b p)=p from rfl];exact h
  have hd := hf.eigenvalues p
  have hp' := present_push hf hm
  rw [hc] at hd hp'
  have hr := rotor_push hz hp hf hc (show 0<determinant Id2*Network.sense b.make p by
    simpa [Id2,determinant,wedge,Network.sense,jac,Raw.make] using hy)
  apply Safe.pull hf
  rw [hc]
  exact normal_safe (Tests.normal (p:=b) hy) hun (mt hf.inverse.infinity hi)
    (simple_push hf hs) (hd.1.trans_lt ht) (hd.2.symm ▸ h.first.2) hr hp'

theorem raw_id {f : Coeff} (h : Rect f) : (Raw.mk (f 3) (f 4) (f 5) (f 1) (f 2) (f 0) (f 6)).make=f := by
  obtain ⟨a,b,c,d,e⟩ := h
  ext i
  fin_cases i <;> simp [Raw.make,a,b,c,d,e]

theorem Three.excludes {f : Coeff} {p q r : Plane} {N : Network f} (h : Three f p q r)
    (hN : N.Pivot p) (hint : N.Interior) (hm : Tests.Present (field f) p) (hr : Rect f)
    (hs : SimpleZeros f) (hi : ¬badInfinity f) (ht : tr f p<0) (hy : 0<p.2) : False := by
  obtain ⟨t,hq,hw,he⟩ := Gain.meets hN (Gain.sided hr h.angle h.k)
  obtain ⟨K,hK,hq',hsep⟩ := Wheel.confined_carrier hint hq
  have hw' : (affine t-p).2=0 := by
    change t.1.2/t.2-p.2=0
    rw [show t.1.2=t.2*p.2 from he,mul_div_cancel_left₀ _ hw.ne',sub_self]
  have ha : Anchored f p K := by
    refine ⟨hK,_,hq',?_⟩
    simp [ang,hom,hw',hr.2.2.1]

  let b : Raw := ⟨f 3,f 4,f 5,f 1,f 2,f 0,f 6⟩
  have he : b.make=f := raw_id hr
  have hp : Node.Focus (jac f p) := by
    rw [Node.Focus,trace_jac,determinant_jac];exact hN.focus
  have hu := @raw_safe b p q r
  rw [he] at hu
  exact hu h hs hi ht hp hy hm K ha hsep

end Chambers.Skies
namespace Chambers.Trine.Data
open Chambers.Affine Wheel Skies Chart
open Offset (Raw)
variable (w : Data)
def original : Raw := ⟨w.f 3,w.f 4,w.f 5,w.f 1,w.f 2,w.f 0,w.f 6⟩

namespace Roots
variable {w} (h : w.Roots) {N : Network w.f}
include h

theorem orig_id : w.original.make = w.f := Skies.raw_id h.chart.1

theorem no_finite (hN : N.Pivot w.p) (hm : Tests.Present (field w.f) w.p) : False := by
  have hS : Ribbon w.f w.p N.support := .inr ⟨_,hN,rfl⟩
  have ht : tr w.f w.p<0 := neg_of_mul_neg_right (h.tp.trans_lt (h.high hS)) h.posA.le
  have hy : 0<w.p.2 := by rw [w.pole];exact one_div_pos.mpr h.posA
  have hi : N.Interior := fun _ hq =>
    (div_pos_iff_of_pos_right (h.rot₁ hS hq)).mp (h.posB.trans_le (h.floor hS hq))
  exact (Skies.three h).excludes hN hi hm h.chart.1 h.regular_roots h.chart.infty.1 ht hy

theorem marks {x : Plane} (hx : vel w.f x=0) (hd : 0 ≤ det w.f x) : x=w.p ∨ x=w.q ∨ x=w.r := by
  have he : det w.f x=det (w.row 1).base x := Tilt.index _ _ _
  exact h.one.positive ((h.fixed _).mp hx) (he ▸ hd)

theorem focus (hp : 0 < w.gate') {x : Plane} (hx : vel w.f x=0) (hd : tr w.f x^2 < 4*det w.f x) :
    x=w.p ∨ x=w.r := by
  rcases h.marks hx (by linarith only [hd,sq_nonneg (tr w.f x)]) with rfl|rfl|rfl
  · exact .inl rfl
  · exact (hd.not_gt (h.inner hp).2).elim
  exact .inr rfl

theorem finite (hp : 0 < w.gate') (hd : w.d≠0) (ht : w.U₂ w.v≠0) : ¬badFinite w.f := by
  rintro ⟨x,hx,hd'|⟨hd',hx'⟩⟩
  · exact h.regular_roots _ hx hd'
  rcases h.marks hx hd'.le with rfl|rfl|rfl
  · exact hd (by rw [←h.tp,hx',mul_zero])
  · exact (h.inner hp).1.ne' hx'
  exact ht (by rw [←h.tv,hx',mul_zero])

theorem no_neutral (hp : 0 < w.gate') : ¬neutral w.f := by
  apply Capture.nonneutral_of_hyperbolic
  intro G hG
  obtain ⟨q,⟨hz,hd⟩,hh,_⟩ := FourCycles.periodic_orbit_mark hG
  rw [field_trace,field_det] at hd
  rcases h.focus hp ((field_eval _ _).symm.trans hz) hd with rfl|rfl
  · exact (h.signed_west.member hz hG hh).2
  exact (h.signed_east.member hz hG hh).2

theorem no_circuit (hp : 0 < w.gate')
    (hl : w.d<0 → 0<w.phase → Tests.Present (field w.f) w.p)
    (hr : 0<w.U₂ w.v → 0<w.phase → Tests.Present (field w.f) w.r) : ¬circuit w.f := by
  intro hc
  obtain ⟨N⟩ := network_of_circuit hc
  obtain ⟨x,hx⟩ := N.pivot_of_three h.chart.infty.1 h.regular_roots h.chart.infty.2
  have hS : Ribbon w.f x N.support := .inr ⟨_,hx,rfl⟩
  rcases h.focus hp hx.zero hx.focus with rfl|rfl
  · exact h.no_finite hx (hl (h.high hS) (h.upper_phase hS))
  exact h.no_mixed hx (hr (h.low hS) (h.lower_phase hS))

theorem regular (hp : 0 < w.gate') (hd : w.d≠0) (ht : w.U₂ w.v≠0)
    (hl : w.d<0 → 0<w.phase → Tests.Present (field w.f) w.p)
    (hr : 0<w.U₂ w.v → 0<w.phase → Tests.Present (field w.f) w.r) : w.f∈U := by
  apply (regular_iff _).mpr
  rintro (hh|hh|hh|hh)
  · exact h.finite hp hd ht hh
  · exact h.chart.infty.1 hh
  · exact h.no_neutral hp hh
  exact h.no_circuit hp hl hr hh

end Roots
end Chambers.Trine.Data
