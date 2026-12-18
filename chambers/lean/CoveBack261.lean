import CoveChart261

/-! Inverting the wall coordinates recovers the field
    without choosing any roots of the angular cubic. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Cove
open FourCycles
variable {v:Site} {m:Plane} {p:Params} {z:ℝ}
namespace Seam
variable (h:Seam p z)
include h
theorem square:Square (encode p z):=⟨h.width,h.exterior,h.interior⟩
theorem xx:X (encode p z)=size p z:=by
  have he:=bell_eq h.q h.wall.apos z
  rw [h.ring_eq,mul_zero] at he
  have h₁:=h.square.den
  have h₂:=sub_pos.mpr h.interior
  have hg:=h.hole
  unfold X D encode size at *
  dsimp only at *
  have ht:0<1-rho p*2:=by linarith only [h₁]
  field_simp;linarith only [he]
theorem qq:Q (encode p z)=p.q:=by
  rw [Q,div_eq_iff h.square.scale.ne',L,h.xx]
  have he:=h.ring_eq
  have hg:=h.hole
  unfold size encode bell at *
  dsimp only
  field_simp;linarith only [he]
theorem tt:T (encode p z)=p.t:=by rw [T,h.qq];rfl
theorem aa:A (encode p z)=p.A:=by
  rw [A,h.tt]
  have ht:=h.tpos
  have ha:=h.wall.apos
  unfold encode rho;dsimp only
  field_simp;ring
theorem nn:n (encode p z)=z:=by
  rw [n,h.tt]
  change 1-((1-z)/p.t)*p.t=z
  rw [div_mul_cancel₀ _ h.tpos.ne'];ring
theorem cc:C (encode p z)=p.C:=by
  rw [C,h.qq,h.tt,h.nn,h.xx]
  have he:=price_eq h.q h.pos
  rw [←h.split.1] at he
  have hz:=h.pos
  have hg:=h.hole
  unfold size
  field_simp
  linarith only [he]
theorem ee:E (encode p z)=p.e:=by
  rw [E,h.qq,h.tt,h.aa,h.nn,h.cc]
  have he:=h.split.2
  unfold tail at he
  linarith only [he]
theorem jj:J (encode p z)=p.j:=by
  rw [J,h.qq,h.tt,h.aa,h.cc,h.ee]
  have he:=h.wall.zero
  rw [Params.α,p.R_at_A h.wall.apos.ne' h.den.ne',div_eq_zero_iff] at he
  linarith only [he.resolve_right (by linarith only [h.wall.apos])]
theorem chart:Chart (encode p z):=⟨h.square,h.square.eq_C.mp (h.cc.symm ▸ h.wall.cp)⟩
theorem recover:plan (encode p z)=p:=by unfold plan;rw [h.qq,h.cc,h.aa,h.ee,h.jj]
end Seam
end Chambers.Sct.Jump.Shoal.Cove
