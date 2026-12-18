import SctMapPush261

/-! A forward path in physical time transports the
    absence of surrounding orbits and saddle loops
    even if its phase comparison is not strict. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.SecWeak.Contact.Variation
open Chambers.Affine Wheel
variable {m : Variation} {s : ℝ} {p : Plane}

def Road.forward (h : m.Road s) : AngleMap where
  R := m.swap 0 s
  I := m.swap s 0
  RI := swap_inv h.last h.first
  IR := swap_inv h.first h.last
  contR := swap_cont h.first h.last
  contI := swap_cont h.last h.first
  scale := swap_scale h.first h.last
  smooth _ hp := Map.back_smooth contDiffAt_const contDiffAt_const contDiffAt_const
    (Map.smooth contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_id h.first hp)
    h.last (Map.nonzero h.first hp)
  linear _ hp := (swap_linear h.first h.last hp).1

theorem Road.transport (h : m.Road s) (hp : p≠0) :
    let q := m.swap 0 s p
    fderiv ℝ (m.swap 0 s) p (vel (m.model 0 (m.D 0)) p) =
      m.ratio 0 s p • (m.radial s q • q+(1-m.φ 0 (m.D 0) p) • perp q) := by
  let q := m.swap 0 s p
  have hq : q≠0 := swap_ne h.first h.last hp
  have he : m.radial 0 p = m.ratio 0 s p*m.radial s q := by
    rw [radial_id h.first hp,radial_id h.last hq,show m.out s q=m.out 0 p from swap_out h.last p]
    have hn : m.θ s q≠0 := (Map.factor_pos h.last hq).ne'
    change _=m.θ 0 p/m.θ s q*_
    field_simp
  obtain ⟨hx,hy⟩ := swap_linear h.first h.last hp
  dsimp only
  rw [expansion h.first hp,map_add,map_smul,map_smul,hx,hy,he,smul_add,smul_smul,smul_smul,smul_smul]
  rw [mul_comm (1-_)]

theorem wedge_phase (p : Plane) (r x y : ℝ) :
    wedge (r • p+(1-x) • perp p) (r • p+(1-y) • perp p)
      =r*(x-y)*Affine.sq p := by simp [perp,wedge,Affine.sq];ring

theorem Road.order (h : m.Road s) : h.forward.Order (m.model 0 (m.D 0)) (m.model s (m.D s)) := by
  constructor
  · intro p hp
    let q:=m.swap 0 s p
    have hq : q≠0:=swap_ne h.first h.last hp
    have hi : 0<m.ratio 0 s p := div_pos (Map.factor_pos h.first hp) (Map.factor_pos h.last hq)
    have hm := h.advance (m.out s q)
    rw [m.phase_id s h.last,show m.out s q=m.out 0 p from swap_out h.last p,m.phase_id 0 h.first] at hm
    have hv : 0≤q.2*(m.φ s (m.D s) q-m.φ 0 (m.D 0) p) := by
      rw [←show m.out s q=m.out 0 p from swap_out h.last p] at hm
      have he : (m.out s q).2=q.2*Map.L (m.A s) (m.B s) (m.H s) q := rfl
      rw [he] at hm
      apply nonneg_of_mul_nonneg_left _ (Map.L_pos h.last q)
      linarith only [hm]
    change 0≤wedge (fderiv ℝ (m.swap 0 s) p (vel (m.model 0 (m.D 0)) p)) (vel (m.model s (m.D s)) q)
    rw [h.transport hp,wedge_scale₁,expansion h.last hq,wedge_phase]
    apply mul_nonneg hi.le
    change 0≤(-q.2*m.density s q/Affine.sq q)*(m.φ 0 (m.D 0) p-m.φ s (m.D s) q)*Affine.sq q
    rw [div_mul_eq_mul_div,div_mul_cancel₀ _ (sq_pos hq).ne']
    have hg : 0≤m.density s q := (h.last.pos hq).le
    linarith only [mul_nonneg hv hg]
  intro p hp hv
  change vel (m.model s (m.D s)) (m.swap 0 s p)=0 at hv
  have hq := h.last.solve (swap_ne h.first h.last hp) hv
  have he : p=(1,0) := by
    apply (Map.bijective h.first).1
    change m.out 0 p=m.out 0 (1,0)
    rw [←swap_out h.last p,hq];simp [out,Map.map,Map.X]
  rw [he];exact (other ..).1

end Chambers.SecWeak.Contact.Variation

namespace Chambers.Sct.Base
open SecWeak.Contact (Variation)
variable {P Q : Base} {m : Variation} {s : ℝ}

theorem Calm.transport (h : P.Calm) (hr : m.Road s) (he : m.model 0 (m.D 0)=P.W)
    (hq : m.model s (m.D s)=Q.W) (v : Q.Loose) (hv : Q.first<0) : Q.Calm := by
  refine ⟨v,v.clean (fun K => ?_),hv⟩
  have ho:=hr.order
  rw [he,hq] at ho
  exact ho.noGuard h.1.sole h.2.1 (P.value.trans_lt h.2.2) (SecWeak.rotor ..)

end Chambers.Sct.Base
