import SctReturnFrame261

/-! On the first-focus wall the damping threshold
    reduces to a linear test in the fixed secant data. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Base
variable {P : Base} {f : Coeff}

def mass (P : Base) := P.a+2*P.b-1

theorem Valid.mass_pos (v : P.Valid) (hd : 0≤P.d) : 0<P.mass := by
  have he : P.mass=P.k+2*P.w+P.d*P.z := by unfold mass k w;ring
  rw [he];have h₁:=v.slope;have h₂:=v.width;have h₃:=v.pos;positivity

theorem resonance.wide (h : P.resonance) (v : P.Valid) : 3*P.b+6≤P.a := by
  have hd : 0<P.d := lt_of_not_ge fun he => (v.negative he).ne h.1
  have hz:=v.pos
  have hm:=v.mass_pos hd.le
  have hp:=v.index_pos
  have hk:=v.slope
  have hc : 0<P.cy := by unfold cy;positivity
  have hW : P.index*P.k=P.w := div_mul_cancel₀ _ hk.ne'
  have ht := h.2.2
  rw [lag,←mul_div_assoc,le_div_iff₀ (by positivity)] at ht
  have he : (4-2*P.index)*(P.cy+P.k)*P.z≤(P.d-(1+2*P.index)*P.z)*P.cy := by
    apply le_of_mul_le_mul_left _ (show 0<1+2*P.index by positivity)
    linarith only [ht]
  have hw : 0≤P.d*P.cy-(5*P.cy+4*P.k-2*P.w)*P.z := by
    rw [←hW];linarith only [he]
  have hv : P.mass*(P.d*P.cy-(5*P.cy+4*P.k-2*P.w)*P.z) =
      (P.a-3*P.b-6)*(P.d+P.mass*P.z) := by
    have h₁:=v.zero
    have h₂:=h.1
    unfold cubic at h₁
    unfold first SecWeak.ell at h₂
    unfold mass cy w k
    linear_combination 5*h₂+5*(P.a+2*P.b-1)*h₁
  have hv := hv ▸ mul_nonneg hm.le hw
  have hh := nonneg_of_mul_nonneg_left hv (show 0<P.d+P.mass*P.z by positivity)
  linarith only [hh]

theorem Loose.small (v : P.Loose) (h : P.a<3*P.b+6) : P.resonanceFree := by
  intro t ht hv he
  have hh : (P.along t).Loose := ⟨v.gap,P.zero_at _,hv⟩
  exact h.not_ge (he.wide (hh.op.valid (neg_pos.mpr ht.2)))

theorem backCarry.light (h : P.backCarry f) (hv : P.op.openBack) (ho : (field f).cycles.encard=1)
    (hs : P.a<3*P.b+6) : negativeAccess f := h.standard hv ho (.inr (h.1.small hs))

end Chambers.Sct.Base
