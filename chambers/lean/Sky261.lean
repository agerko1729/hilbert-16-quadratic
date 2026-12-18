import Nonfocal261

/-! Homogeneous affine charts of a recurrent network, including points
and tracks on the equator. The old clock and the old sphere normalization
are retained. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Network
open Chambers.Affine
variable {f g : Coeff} {N : Network f}

theorem disk_mem {q : Space} (hq : q ∈ N.support) : q ∈ disk := by
  rcases hq with hq|⟨a,b,z,e,t,rfl⟩
  · exact (N.isSaddle hq).1
  exact e.orbit.mem t

def high (M : Matrix2) (u : Plane) (q : Space) := act M q.1+q.2 • u
def low (G : Space → Plane) (q : Space) := (q.2)⁻¹ • G q

theorem scale_low (G : Space → Plane) {q : Space} (hw : q.2 ≠ 0) :
    q.2 • low G q = G q := by simp [low,smul_smul,hw]

theorem low_eq (M : Matrix2) (u : Plane) {q : Space} (hw : q.2 ≠ 0) :
    low (high M u) q = act M (affine q)+u := by
  ext <;> simp [low,high,act,affine] <;> field_simp

theorem hom_low (g : Coeff) (G : Space → Plane) {q : Space} (hw : q.2 ≠ 0) :
    hom g (G q) q.2 = q.2^2 • vel g (low G q) := by
  have he := hom_affine (f:=g) (z:=(G q,q.2)) hw
  have hh : affine (G q,q.2) = low G q := by ext <;> simp [affine,low,div_eq_inv_mul]
  simpa only [hh] using he

structure Sky (N : Network f) (g : Coeff) (G : Space → Plane) : Prop where
  cont : Continuous G
  knot : ∀ p ∈ N.knots, p.2 ≠ 0 → vel g (low G p) = 0 ∧ det g (low G p) < 0
  top : ∀ p ∈ N.knots, p.2 = 0 →
    G p ≠ 0 ∧ ang g (G p) = 0 ∧ 0 < turn g (G p)*radial g (G p,0)
  rest : ∀ p ∈ N.knots, hom g (G p) p.2 = radial f p • G p
  moving : ∀ a b z, N.Track a b z → ∀ t, (z t).2 ≠ 0 → vel g (low G (z t)) ≠ 0
  equator : ∀ a b z, N.Track a b z → ∀ t, (z t).2 = 0 → ang g (G (z t)) ≠ 0
  ode : ∀ a b z, N.Track a b z → ∀ t,
    HasDerivAt (G ∘ z) (hom g (G (z t)) (z t).2 - radial f (z t) • G (z t)) t

variable {M : Matrix2} {u : Plane}

theorem high_delta (h : Pushes M u f g) (q : Space) :
    high M u (compact f q) = hom g (high M u q) q.2 - radial f q • high M u q := by
  have he : hom g (high M u q) q.2 = act M (hom f q.1 q.2) := h.action q
  rw [he]
  ext <;> simp [compact,high,act] <;> ring

theorem sky (N : Network f) (h : Pushes M u f g) : N.Sky g (high M u) := by
  constructor
  · unfold high act; fun_prop
  · intro p hp hw
    have hs := N.isSaddle hp
    rw [low_eq M u hw,h.forward,(finite_zero hw hs.2.1).2,act_zero,(h.eigenvalues _).2]
    exact ⟨rfl,(hs.2.2.resolve_right fun h => hw h.1).2⟩
  · rintro ⟨p,w⟩ hp hw
    change w = 0 at hw
    subst w
    obtain ⟨_,hn,ha,hs⟩ := Equator.data (N.isSaddle hp)
    simp only [high,zero_smul,add_zero]
    exact ⟨h.act_ne hn,by rw [h.angular,ha,mul_zero],h.positive_ratio hn ha hs⟩
  · intro p hp
    have ha := high_delta h p
    rw [(N.isSaddle hp).2.1] at ha
    have hz : high M u 0 = 0 := by simp [high,act_zero]
    rw [hz] at ha
    exact sub_eq_zero.mp ha.symm
  · intro a b z e t hw
    rw [low_eq M u hw,h.forward]
    exact h.act_ne (e.orbit.affine_moving hw)
  · intro a b z e t hw
    rw [high,hw,zero_smul,add_zero,h.angular]
    refine mul_ne_zero h.nonsingular ?_
    have ht := (e.orbit.boundary_rate t hw).2
    intro he; rw [he] at ht; norm_num at ht
  intro a b z e t
  rw [←high_delta h]
  have ht := ((extFrame M u).hasFDerivAt.comp_hasDerivAt t (e.orbit.ode t))
  simpa [Function.comp_def,ext_apply,high] using ht.hasFDerivAt.fst.hasDerivAt

variable {G : Space → Plane} (C : N.Sky g G) {a b q : Space} {z : ℝ → Space}
include C

theorem Sky.X (e : N.Track a b z) (t : ℝ) :
    HasDerivAt (fun t => (G (z t)).1)
      ((hom g (G (z t)) (z t).2).1 - radial f (z t)*(G (z t)).1) t := by
  simpa using (C.ode _ _ _ e t).hasFDerivAt.fst.hasDerivAt

theorem Sky.Y (e : N.Track a b z) (t : ℝ) :
    HasDerivAt (fun t => (G (z t)).2)
      ((hom g (G (z t)) (z t).2).2 - radial f (z t)*(G (z t)).2) t := by
  simpa using (C.ode _ _ _ e t).hasFDerivAt.snd.hasDerivAt

theorem Sky.avoids {p : Plane} (hv : vel g p = 0) (hd : 0 < det g p) (hq : q ∈ N.support) :
    G q ≠ q.2 • p := by
  intro he
  by_cases hw : q.2 = 0
  · rw [hw,zero_smul] at he
    rcases hq with h|⟨a,b,z,e,t,rfl⟩
    · exact (C.top _ h hw).1 he
    exact C.equator _ _ _ e t hw (by simp [he,ang])
  have hh : low G q = p := by simp [low,he,smul_smul,hw]
  rcases hq with h|⟨a,b,z,e,t,rfl⟩
  · exact (hh ▸ (C.knot _ h hw).2).not_gt hd
  exact C.moving _ _ _ e t hw (hh ▸ hv)

end Chambers.Network