import HyperPath261
import HyperNear261

/-! A vacant component reaches a specified sign sector when it
has a representative there. Equal sectors give equal components. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Duet.Hyper
open Chambers.Chart
variable {f g : Coeff} {p q : Plane} {k a x y : ℝ}

def Via (f : Coeff) (k a x y : ℝ) := ∃ g, JoinedIn U f g ∧ Wheel.NoOrbit g ∧ Form g ∧
  0 < k*(g 3-1) ∧ 0 < a*g 6 ∧ ∃ p q, Pair g p q ∧ 0 < x*p.1 ∧ 0 < y*q.1

theorem Via.joined (h : Via f k a x y) (h' : Via g k a x y) : JoinedIn U f g := by
  obtain ⟨u,hu,hn,hc,hk,ha,p,q,hp,hx,hy⟩ := h
  obtain ⟨v,hv,hn',hc',hk',ha',p',q',hp',hx',hy'⟩ := h'
  have he := connect hp hp' hu.target_mem hv.target_mem hn hn' hc hc'
    (Node.Pair.Patch.sign_cross hk hk') (Node.Pair.Patch.sign_cross ha ha')
    (Node.Pair.Patch.sign_cross hx hx') (Node.Pair.Patch.sign_cross hy hy')
  exact hu.trans (he.trans hv.symm)

theorem Via.transport (h : Via g k a x y) (hj : JoinedIn U f g) : Via f k a x y := by
  obtain ⟨z,hz,h⟩ := h
  exact ⟨z,hj.trans hz,h⟩

def Place (a x : ℝ) := {p : Plane | 0 < x*p.1 ∨ a*x*p.2 < 0}

theorem place_open (a x : ℝ) : IsOpen (Place a x) :=
  (isOpen_lt continuous_const (continuous_const.mul continuous_fst)).union
    (isOpen_lt (continuous_const.mul continuous_snd) continuous_const)

theorem place_sign (hh : p ∈ Place a x) (hf : Rect f) (hp : p ∈ zeros f) (ha : 0 < a*f 6) :
    0 < x*p.1 := by
  rcases hh with h|h
  · exact h
  have he := hf.xy hp
  have hc : (a*x*p.2)*(x*p.1) = -(a*f 6)*x^2 := by linear_combination a*x^2*he
  have hx : x ≠ 0 := by intro he; simp [he] at h
  have hb : (a*x*p.2)*(x*p.1) < 0 := by rw [hc]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos ha) (sq_pos_of_ne_zero hx)
  exact pos_of_mul_neg_right hb h.le

theorem bridge (h : Tilt.Nodes f p q) (hz : f 6 = 0) (hk : 0 < k*(f 3-1)) (ha : a ≠ 0)
    (hx : p ∈ Place a x) (hy : q ∈ Place a y) : Via f k a x y := by
  obtain ⟨g,hj,hg,he,hn,p',hp',q',hq',h'⟩ := pick h.regular h.form h.pair hz _ _
    ((place_open _ _).mem_nhds hx) ((place_open _ _).mem_nhds hy) _ ha
  exact ⟨g,hj,vacancy hj h.vacant,hg,by rwa [he],hn,p',q',h',
    place_sign hp' hg.1 h'.source.1 hn,place_sign hq' hg.1 h'.sink.1 hn⟩

def Unit (a : ℝ) := a = 1 ∨ a = -1

theorem unit_sign {r : ℝ} (h : r ≠ 0) : ∃ a, Unit a ∧ 0 < a*r := by
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨-1,.inr rfl,by simpa⟩
  exact ⟨1,.inl rfl,by simpa⟩

end Chambers.Duet.Hyper
