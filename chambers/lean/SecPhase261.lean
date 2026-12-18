import SecSwap261

/-! Differentiating at fixed transformed angle. The derivative
of the angular cubic contains the square of its moving double
factor, so its sign is fixed on each open semicircle. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.SecWeak.Contact.Motion
open Chambers.Affine
variable (m : Motion) (s : ℝ)

def φ (d : ℝ) (p : Plane) := (m.K+1)*(m.out s p).1-m.K*p.1+d*p.2
def phase (q : Plane) := (m.K+1)*q.1-m.K*(m.inv s q).1+m.D s*(m.inv s q).2

theorem phase_id (hs : m.ok s) (p : Plane) : m.phase s (m.out s p)=m.φ s (m.D s) p := by
  unfold phase φ
  rw [show m.inv s (m.out s p)=p from Map.back_map hs p]

theorem cubic_speed (x y : ℝ) : (m.K*y+m.D s*x)*(3*m.gain s*x-m.push s*y)+
    3*m.speed s*m.density s (x,y)=3*(m.A s*m.speed s+m.D s*m.gain s)*(x+m.T s*y)^2 := by
  have he : m.K=(1+m.T s^2)*m.speed s+m.D s*m.T s := by linarith only [m.speed_id s]
  unfold density SecWeak.D A B H R push gain
  rw [he]
  ring

variable {m s} {q : Plane}
theorem inv_diff (hs : m.ok s) (hq : q≠0) : DifferentiableAt ℝ (fun z => m.inv z q) s := by
  have hd : ContDiffAt ℝ 1 m.D s := by
    unfold D root T
    fun_prop (disch := positivity)
  have ht : ContDiffAt ℝ 1 m.T s := by unfold T;fun_prop
  have hb : ContDiffAt ℝ 1 m.B s := by unfold B;fun_prop
  have ha : ContDiffAt ℝ 1 m.A s := by unfold A;fun_prop
  have hh : ContDiffAt ℝ 1 m.H s := by unfold H R;fun_prop
  exact (Map.back_smooth ha hb hh contDiffAt_const hs hq).differentiableAt one_ne_zero

theorem inv_tangent (hs : m.ok s) (hq : q.2≠0) :
    let p := m.inv s q
    ∃ β : ℝ, HasDerivAt (fun z => m.inv z q) (β • perp p) s ∧
      3*m.density s p*β=p.2*(3*m.gain s*p.1-m.push s*p.2) := by
  let u := fun z => m.inv z q
  let p := u s
  have hn : q≠0 := fun h => hq (congrArg Prod.snd h)
  have hp : p≠0 := Map.back_ne hs hn
  have hy : p.2≠0 := by
    intro he
    have h : p.2*Map.L (m.A s) (m.B s) (m.H s) p=q.2 := congrArg Prod.snd (Map.map_back hs q)
    rw [he,zero_mul] at h;exact hq h.symm
  have hnear : ∀ᶠ t in 𝓝 s, m.ok t := Map.near_gap m.cA.continuousAt m.cB.continuousAt m.cH.continuousAt hs
  have hsquare : Affine.sq ∘ u =ᶠ[𝓝 s] fun _ => Affine.sq q := by
    filter_upwards [hnear] with t ht
    exact (Map.square ht _).symm.trans (congrArg Affine.sq (Map.map_back ht q))
  have hsq := (hasDerivAt_const s (Affine.sq q)).congr_of_eventuallyEq hsquare
  let v := deriv u s
  let β := wedge p v/Affine.sq p
  have hd : HasDerivAt u v s := (inv_diff hs hn).hasDerivAt
  have hdot : Map.dot p v=0 := by
    have h := (Map.square_diff hd).unique hsq
    unfold Map.dot p;linarith only [h]
  have hv : v=β • perp p := by rw [Map.frame hp v,hdot,zero_div,zero_smul,zero_add]
  rw [hv] at hd
  refine ⟨β,hd,?_⟩
  have dx : HasDerivAt (fun t => (m.inv t q).1) (β*(-p.2)) s := hd.fst
  have dy : HasDerivAt (fun t => (m.inv t q).2) (β*p.1) s := hd.snd
  have h₁ := ((m.a_diff s).sub (m.b_diff s)).mul (dx.pow 3)
  have h₂ := (((m.b_diff s).const_mul 3).mul dx).mul hsq
  have h₃ := (m.h_diff s).mul (dy.pow 3)
  have he := (h₁.add h₂).sub h₃
  have hz : ∀ᶠ t in 𝓝 s, (m.K+1)*Affine.sq q*q.1 =
      (m.A t-m.B t)*(u t).1^3+3*m.B t*(u t).1*Affine.sq (u t)-m.H t*(u t).2^3 := by
    filter_upwards [hnear,hsquare] with t ht hi
    have hf := Map.xform ht (Map.back_ne ht hn)
    have hx : Map.X (m.A t) (m.B t) (m.H t) (u t)=q.1 := congrArg Prod.fst (Map.map_back ht q)
    change Affine.sq (u t)=Affine.sq q at hi
    rw [←m.weight t,←hi,←hx]
    exact hf
  have hj := (he.congr_of_eventuallyEq hz).unique (hasDerivAt_const s _)
  change 3*m.density s p*β=p.2*(3*m.gain s*p.1-m.push s*p.2)
  apply mul_left_cancel₀ hy
  simp only [comp_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,show u s=p from rfl,show m.inv s q=p from rfl] at hj
  unfold density SecWeak.D Affine.sq at *
  linear_combination -hj

theorem phase_rate (hs : m.ok s) (hq : q.2≠0) :
    let p := m.inv s q
    HasDerivAt (fun z => m.phase z q)
      (p.2*(m.A s*m.speed s+m.D s*m.gain s)*(p.1+m.T s*p.2)^2/m.density s p) s := by
  let p := m.inv s q
  have hp : p≠0 := Map.back_ne hs (fun h => hq (congrArg Prod.snd h))
  obtain ⟨β,hd,hv⟩ := inv_tangent hs hq
  have dx : HasDerivAt (fun t => (m.inv t q).1) (β*(-p.2)) s := hd.fst
  have dy : HasDerivAt (fun t => (m.inv t q).2) (β*p.1) s := hd.snd
  have he := ((dx.const_mul m.K).const_sub ((m.K+1)*q.1)).add ((m.d_diff s).mul dy)
  apply he.congr_deriv
  change -(m.K*(β*(-p.2)))+(m.speed s*p.2+m.D s*(β*p.1))=
    p.2*(m.A s*m.speed s+m.D s*m.gain s)*(p.1+m.T s*p.2)^2/m.density s p
  apply (eq_div_iff (hs.pos hp).ne').mpr
  linear_combination (m.K*p.2+m.D s*p.1)/3*hv+p.2/3*(m.cubic_speed s p.1 p.2)

end Chambers.SecWeak.Contact.Motion
