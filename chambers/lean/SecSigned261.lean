import SecPhase261

/-! Angular motion relative to the earlier secant. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.SecWeak.Contact.Motion
open Chambers.Affine
variable {m : Motion} {s d : ℝ} {p : Plane}

def Road (m : Motion) (s : ℝ) := 0≤s ∧ ∀ t∈Icc 0 s, m.Clear t ∧ m.ok t
theorem Road.first (h : m.Road s) : m.ok 0 := (h.2 _ ⟨le_rfl,h.1⟩).2
theorem Road.last (h : m.Road s) : m.ok s := (h.2 _ ⟨h.1,le_rfl⟩).2

theorem Road.advance (h : m.Road s) (q : Plane) :
    q.2*m.phase 0 q ≤ q.2*m.phase s q := by
  by_cases he : q.2=0
  · simp [he]
  have hi : MonotoneOn (fun t => q.2*m.phase t q) (Icc 0 s) := by
    have hd (t : ℝ) (ht : t∈Icc 0 s) := (phase_rate (h.2 _ ht).2 he).const_mul q.2
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    have ht := interior_subset ht
    rw [(hd t ht).deriv]
    obtain ⟨hv,hg⟩ := h.2 _ ht
    let p := m.inv t q
    have hp : p≠0 := Map.back_ne hg (fun e => he (congrArg Prod.snd e))
    have hq : q.2=p.2*Map.L (m.A t) (m.B t) (m.H t) p := congrArg Prod.snd (Map.map_back hg q).symm
    have h₁ : 0≤q.2*p.2 := by
      rw [hq];linarith only [mul_nonneg (sq_nonneg p.2) (Map.L_pos hg p).le]
    have h₂ := add_pos (mul_pos hv.positive hv.speed) (mul_pos hv.trace hv.gain_pos)
    rw [←mul_div_assoc,←mul_assoc,←mul_assoc]
    exact div_nonneg (mul_nonneg (mul_nonneg h₁ h₂.le) (sq_nonneg _)) (hg.pos hp).le
  exact hi ⟨le_rfl,h.1⟩ ⟨h.1,le_rfl⟩ h.1

theorem Road.greater (h : m.Road s) (hd : d≤m.D 0) (p : Plane) :
    let q := m.swap s 0 p
    0≤q.2*(m.φ s (m.D s) p-m.φ 0 d q) := by
  let q := m.swap s 0 p
  have hq : m.out 0 q=m.out s p := swap_out h.first p
  have hi := h.advance (m.out s p)
  rw [m.phase_id s h.last,←hq,m.phase_id 0 h.first] at hi
  let l := Map.L (m.A 0) (m.B 0) (m.H 0) q
  have hl : 0<l := Map.L_pos h.first q
  change q.2*l*m.φ 0 (m.D 0) q≤q.2*l*m.φ s (m.D s) p at hi
  have he : q.2*m.φ 0 (m.D 0) q≤q.2*m.φ s (m.D s) p := by
    apply le_of_mul_le_mul_right _ hl
    linarith only [hi]
  change 0≤q.2*(m.φ s (m.D s) p-m.φ 0 d q)
  unfold φ at he ⊢
  linarith only [he,mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg q.2)]

def radial (m : Motion) (s : ℝ) (p : Plane) := -p.2*m.density s p/Affine.sq p
def model (m : Motion) (s d : ℝ) := S (m.A s) (m.B s) (m.H s) d

theorem expansion (hs : m.ok s) (hp : p≠0) (d : ℝ) :
    vel (m.model s d) p=m.radial s p • p + (1-m.φ s d p) • perp p := by
  have hn := (sq_pos hp).ne'
  have hw := (Map.denom hs).ne'
  have hk : m.K=m.A s+2*m.B s-1 := by linarith only [m.weight s]
  have ha := hs.1
  have hb := hs.bpos
  ext <;> simp [model,S,vel,hom,radial,density,SecWeak.D,φ,out,Map.map,Map.X,Map.Q,hk,perp] <;>
    field_simp <;> unfold Affine.sq <;> ring

theorem radial_id (hs : m.ok s) (hp : p≠0) :
    m.radial s p= -(m.out s p).2*(m.K+1)/3*m.θ s p := by
  have hn := (sq_pos hp).ne'
  have hw := (Map.denom hs).ne'
  have hl := (Map.L_pos hs p).ne'
  rw [←m.weight s]
  unfold radial out Map.map θ Map.factor density
  field_simp

theorem transported (h : m.Road s) (hp : p≠0) :
    let q := m.swap s 0 p
    fderiv ℝ (m.swap s 0) p (vel (m.model s (m.D s)) p) =
      m.ratio s 0 p • (m.radial 0 q • q+(1-m.φ s (m.D s) p) • perp q) := by
  let q := m.swap s 0 p
  have hq : q≠0 := swap_ne h.last h.first hp
  have he : m.radial s p = m.ratio s 0 p*m.radial 0 q := by
    rw [radial_id h.last hp,radial_id h.first hq,show m.out 0 q=m.out s p from swap_out h.first p]
    have hn : m.θ 0 q≠0 := (Map.factor_pos h.first hq).ne'
    change _=m.θ s p/m.θ 0 q*_
    field_simp
  obtain ⟨hx,hy⟩ := swap_linear h.last h.first hp
  dsimp only
  rw [expansion h.last hp,map_add,map_smul,map_smul,hx,hy,he,smul_add,smul_smul,smul_smul,smul_smul]
  rw [mul_comm (1-_)]

end Chambers.SecWeak.Contact.Motion
