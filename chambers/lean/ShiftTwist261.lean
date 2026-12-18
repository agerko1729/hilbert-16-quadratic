import ShiftEndpoint261
import DuplexWeak261

/-! A sloping displacement moves both saddle knots off the guard
while creating opposite displacements of the two traces. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Wheel.Rail
open Chambers.Affine
variable {f g : Coeff} {K : Set Plane} {p q : Plane} {t : ℝ}
    (r : Rail g) (h : Guard g K)
    (hs : ∀ p ∈ rim K, vel g p = 0 → det g p < 0)
include r h hs

theorem reaches
    (hy : ∀ p : Plane, vel g p = 0 → p.2 = 0 → 0 ≤ det g p)
    (hk : ∀ p ∈ closure (inner K), ∃ t : ℝ, 0<t ∧ vel g p=vel f p+(0,t*p.2))
    (hz : vel f 0=0) (hd : 0<det f 0) (ht : 0<tr f 0) (ht' : 0<tr g 0)
    (hfin : (zeros g).Finite) (hf : (zeros f).Finite) : Tests.At f 0 := by
  have ha : PartialTurn f g K := by
    intro p hp
    obtain ⟨t,ht,he⟩ := hk p hp
    have hl : 0 ≤ r.L p := by
      rcases h.closure_cases hp with hp|hp
      · exact (r.positive h hs hp).le
      exact r.nonneg h hs hp
    have hu : vel f p = vel g p - (0,t*p.2) := eq_sub_of_add_eq he.symm
    have hv : wedge (vel g p) (vel f p) = t*r.c*p.2^2*r.L p := by
      rw [hu]; simp [wedge,r.field,L,S]; ring
    rw [hv]
    exact mul_nonneg (mul_nonneg (mul_nonneg ht.le r.scale.le) (sq_nonneg _)) hl
  have hh (p : Plane) (hp : p ∈ closure (inner K)) (hv : vel f p=0) : p=0 := by
    obtain ⟨t,ht,he⟩ := hk p hp
    by_contra hne
    have hz : vel g p = (0,t*p.2) := by rw [he,hv,zero_add]
    have hm : vel g p ≠ 0 := by
      intro hh
      rcases h.closure_cases hp with hp|hp
      · exact spin_move (h.positive hp hne) hh
      have hx : t*p.2 = 0 := congrArg Prod.snd (hz.symm.trans hh)
      exact (hs _ hp hh).not_ge (hy _ hh ((mul_eq_zero.mp hx).resolve_left ht.ne'))
    have hx : p.2 ≠ 0 := by intro he; apply hm; simp [hz,he]
    have hg := congrArg Prod.fst hz
    rw [r.field] at hg
    have he : r.L p = 0 :=
      (mul_eq_zero.mp hg).resolve_left (mul_ne_zero (neg_ne_zero.mpr r.scale.ne') hx)
    rcases h.closure_cases hp with hp|hp
    · exact (r.positive h hs hp).ne' he
    exact hm (r.contact h hs hp he)
  have hr := inward_rotor h.toRotor ht' hz hd ht
    (Filter.Eventually.mono ((inner_open h.finiteSize.isClosed).mem_nhds h.origin) (fun _ hp => ha _ (subset_closure hp)))
  obtain ⟨z,hz',hw,_⟩ := h.winds_within hr ⟨hz,hd,ht⟩ ha hfin
  obtain ⟨G,hG,hp⟩ := hz'.loop hf (fun _ hp hv => hz'.outside (hh _ (hw hp) hv ▸ hp))
  exact ⟨hz,hd,.inr ⟨G,hG,h.center (hp.trans hw) hG (fun _ hp => hh _ (subset_closure hp))⟩⟩
end Chambers.Wheel.Rail

namespace Chambers.Twin.Pair
open Chambers.Affine Wheel
variable {a : Pair} {e v : ℝ} {K : Set Plane}

def twist (a : Pair) (v : ℝ) := {a with β:=a.β+v, c:=a.c-a.μ*v}
def half (a : Pair) := (1-a.ρ)/2
def lower (a : Pair) (e v : ℝ) := e-(a.ρ+a.half)*v
def twisted (a : Pair) (e v : ℝ) := (a.twist v).form (a.lower e v)

theorem zero_twist (a : Pair) (e : ℝ) : a.twisted e 0=a.form e := by simp [twisted,twist,lower]
theorem continuous_twist (a : Pair) (e : ℝ) : Continuous (a.twisted e) := by
  apply continuous_pi
  intro i;fin_cases i <;> simp [twisted,form,twist,lower] <;> fun_prop

theorem Good.halfpos (h : a.Good) : 0<a.half := by
  unfold half;linarith only [a.width h (i:=1) (by norm_num)]

theorem RailData.twisted (h : a.RailData) (hb : 0<tr (a.form e) (-1,0))
    (hg : Guard (a.atMark (-1) e) K)
    (hs : ∀ p∈rim K,vel (a.atMark (-1) e) p=0 → det (a.atMark (-1) e) p<0)
    (hv : 0<v) (ht : 0<tr (a.twisted e v) (-1,0)) (hq : (a.twist v).RailData) :
    Tests.At (a.twisted e v) (-1,0) := by
  have hi : (-1:ℝ)^2=1 := by norm_num
  let r := a.rail h.good h.skew hi e
  let b := a.twist v
  let d := a.lower e v
  have hk (p : Plane) (hp : p ∈ closure (inner K)) :
      ∃ t : ℝ,0<t ∧ vel (a.atMark (-1) e) p=vel (b.atMark (-1) d) p+(0,t*p.2) := by
    have hl : 0≤r.L p := by
      rcases hg.closure_cases hp with hp|hp
      · exact (r.positive hg hs hp).le
      exact r.nonneg hg hs hp
    refine ⟨v*(r.L p+a.half),mul_pos hv (add_pos_of_nonneg_of_pos hl h.good.halfpos),?_⟩
    rw [a.spec hi,b.spec hi]
    ext <;> simp [b,d,twist,lower,r,rail,Rail.L,Rail.S];ring
  have hz : vel (b.atMark (-1) d) 0=0 := by
    rw [←base hi,(b.frame hi d).forward,b.root hi,act_zero,base hi]
  have hm := r.reaches hg hs (a.good_axis h.good hi e) hk hz (mark_index hq.good hi d)
    (by rw [mark_trace hi];exact ht) (by rw [mark_trace hi];exact hb) (h.mark_finite hi e) (hq.mark_finite hi d)
  have ha := hm.push (b.frame hi d).inverse
  rw [←base hi,act_add,inv_act _ _ (b.frame hi d).nonsingular] at ha
  simpa only [Pair.twisted,b,d,add_neg_cancel_right] using ha

end Chambers.Twin.Pair