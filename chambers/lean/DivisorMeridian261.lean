import DivisorSpread261

/-! A meridian joins the pivot to a direction on the network.
For a negative exponent, a nonpositive value of the divisor
strictly inside a meridian persists under clockwise rotation. -/
open Filter Set Function
open scoped Topology
noncomputable section
namespace Chambers.Divisor
open Chambers.Affine Sense
variable {f : Coeff} {N : Network f} {q : Space}

theorem inside_spin (h : N.Pivot 0) (hs : Network.sense f 0 < 0)
    (hq : q ∈ N.support) {b : ℝ} (hb : q.2 < b) : wedge q.1 (hom f q.1 b) < 0 := by
  have hn : q.1 ≠ 0 := by simpa [vector] using h.vector_ne hq
  have hh := neg_of_mul_pos_right (h.rotation hn) hs.le
  have ha : wedge q.1 (hom f q.1 q.2) ≤ 0 := by
    have he : wedge q.1 (hom f q.1 q.2) = wedge q.1 (compact f q).1 := by simp [compact,wedge]; ring
    rw [he]
    rcases hq with hq | ⟨i,j,z,e,t,rfl⟩
    · rw [(N.isSaddle hq).2.1]; simp [wedge]
    exact (spin h hs e t).le
  have he (w : ℝ) : wedge q.1 (hom f q.1 w) = w*K f 0 q.1+ang f q.1 := by
    simpa [speed,vector] using wedge_speed h.zero (q.1,w)
  rw [he] at ha ⊢
  exact lt_of_lt_of_le (add_lt_add_left (mul_lt_mul_of_neg_right hb hh) _) ha

namespace Gauge
variable (C : Gauge f)

def Scale := ∀ (a : ℝ), 0 < a → ∀ z, 0 < C.U (a • z) ↔ 0 < C.U z
def Bad : Set Space := {q | ∃ t ∈ Icc (0:ℝ) 1, C.U (t • q.1,1-t+t*q.2) ≤ 0}

theorem closed_bad : IsClosed C.Bad := by
  let S : Set (Space × (Icc (0:ℝ) 1)) := {r | C.U ((r.2:ℝ) • r.1.1,1-r.2.val+r.2.val*r.1.2) ≤ 0}
  have hc : IsClosed S := by
    apply isClosed_le _ continuous_const
    exact C.smooth.continuous.comp (by fun_prop)
  have he : Prod.fst '' S = C.Bad := by
    ext q
    constructor
    · rintro ⟨⟨x,⟨t,ht⟩⟩,hs,rfl⟩; exact ⟨t,ht,hs⟩
    rintro ⟨t,ht,hs⟩; exact ⟨(q,⟨t,ht⟩),hs,rfl⟩
  rw [←he]
  exact isClosedMap_fst_of_compactSpace _ hc

theorem bad_iff (hh : C.Scale) (ho : 0 < C.U (0,1)) :
    q ∈ C.Bad ↔ ∃ b, q.2 ≤ b ∧ C.U (q.1,b) ≤ 0 := by
  constructor
  · rintro ⟨t,ht,hb⟩
    have he : t ≠ 0 := by rintro rfl; simp at hb; exact ho.not_ge hb
    have hp := lt_of_le_of_ne ht.1 he.symm
    let b := q.2 + (1-t)/t
    refine ⟨b,le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr ht.2) hp.le),le_of_not_gt fun h => ?_⟩
    have hr := (hh _ hp _).2 h
    have hv : t • (q.1,b) = (t • q.1,1-t+t*q.2) := by
      refine Prod.ext rfl ?_
      dsimp [b]; field_simp; ring
    rw [hv] at hr
    exact hr.not_ge hb
  rintro ⟨b,hb,hn⟩
  let t := 1/(1+b-q.2)
  have he : 0 < 1+b-q.2 := by linarith
  have hp : 0 < t := div_pos one_pos he
  have hv : t • (q.1,b) = (t • q.1,1-t+t*q.2) := by
    refine Prod.ext rfl ?_
    dsimp [t]; field_simp; ring
  refine ⟨t,⟨hp.le,(div_le_one he).2 (by linarith)⟩,?_⟩
  rw [←hv]
  exact le_of_not_gt fun h => hn.not_gt ((hh t hp _).1 h)

theorem tilt (hh : C.Scale) (ho : 0 < C.U (0,1)) (hb : C.b < 0)
    {w : ℝ} (hw : q.2 < w) (ht : wedge q.1 (hom f q.1 w) < 0) (he : C.U (q.1,w) ≤ 0) :
    ∀ᶠ r in 𝓝 q, wedge q.1 r.1 < 0 → r ∈ C.Bad := by
  let u := hom f q.1 w
  let m : Space := (q.1,w)
  let F := fun t : ℝ => C.U (m+t • (u,0))
  have hs : ∀ᶠ t in 𝓝[>] (0:ℝ), F t < 0 := by
    have hf : F 0 = C.U m := by simp only [F,zero_smul,add_zero]
    have hr : HasDerivAt (fun t : ℝ => m+t • (u,0)) (u,0) 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (u,(0:ℝ))).const_add m
    have hd : HasDerivAt F (fderiv ℝ C.U m (u,0)) 0 :=
      (C.diff _).hasFDerivAt.comp_hasDerivAt_of_eq 0 hr (by simp)
    rcases lt_or_eq_of_le he with he|he
    · exact (hd.continuousAt.eventually_lt_const (hf.trans_lt he)).filter_mono nhdsWithin_le_nhds
    have hn : q.1 ≠ 0 := by intro h; simp [wedge,h] at ht
    have hv := C.pos m hn
    rw [psi,show C.U m=0 from he,zero_mul,zero_add] at hv
    have hp := neg_of_mul_pos_right hv hb.le
    filter_upwards [rises hd.neg (neg_pos.mpr hp)] with t hr
    simpa [hf,m,he] using hr
  let k := fun r : Space => wedge r.1 u / wedge q.1 u
  let s := fun r : Space => wedge q.1 r.1 / wedge r.1 u
  have hk : Continuous k := by unfold k wedge; fun_prop
  have hden : Continuous (fun r : Space => wedge r.1 u) := by unfold wedge; fun_prop
  have hsn : ContinuousAt s q :=
    (show Continuous (fun r : Space => wedge q.1 r.1) by unfold wedge; fun_prop).continuousAt.div
      hden.continuousAt ht.ne
  have hq : k q=1 := div_self ht.ne
  have hr : s q=0 := by simp [s,wedge,mul_comm]
  have he' : ∀ᶠ r in 𝓝 q, 0 < s r → F (s r) < 0 := by
    have hsl := hsn.tendsto
    rw [hr] at hsl
    exact hsl.eventually (eventually_nhdsWithin_iff.1 hs)
  have hw' : ∀ᶠ r in 𝓝 q, r.2 < k r*w :=
    continuous_snd.continuousAt.eventually_lt (hk.mul continuous_const).continuousAt (by simpa [hq] using hw)
  filter_upwards [hden.continuousAt.eventually_lt_const ht,he',hw'] with r hneg hs' hw'' hwt
  have hk' : 0 < k r := div_pos_of_neg_of_neg hneg ht
  have hlt := hs' (div_pos_of_neg_of_neg hwt hneg)
  have hvec : k r • (m+s r • (u,0)) = (r.1,k r*w) := by
    simp only [k,s,m]
    ext <;> simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul,
      mul_zero,add_zero]
    all_goals field_simp [show wedge r.1 u ≠ 0 from hneg.ne,show wedge q.1 u ≠ 0 from ht.ne]
    all_goals unfold wedge; ring
  apply (C.bad_iff hh ho).2
  refine ⟨_,hw''.le,le_of_not_gt fun hp => ?_⟩
  rw [←hvec] at hp
  exact hlt.not_ge ((hh _ hk' _).mp hp).le

theorem meridian (h : N.Pivot 0) (hs : Network.sense f 0 < 0)
    (hh : C.Scale) (ho : 0 < C.U (0,1)) (hb : C.b < 0) {v : Plane} (hv : v ≠ 0)
    (hr : ∀ w ≥ (0:ℝ), 0 < C.U (v,w)) :
    ∀ q ∈ N.support, ∀ w ≥ q.2, 0 < C.U (q.1,w) := by
  obtain ⟨a,ha,t,ht,he⟩ := h.ray hv
  simp only [vector,smul_zero,sub_zero] at he
  have ha' (w) (hw : a.2 ≤ w) : 0 < C.U (a.1,w) := by
    have hv' := (hh t ht _).2 (hr (w/t) (div_nonneg ((N.disk_mem ha).2.trans hw) ht.le))
    simpa [he,mul_div_cancel₀ w ht.ne'] using hv'
  have hn : a ∉ C.Bad := by
    rw [C.bad_iff hh ho]
    rintro ⟨b,hb',he⟩; exact (ha' _ hb').not_ge he
  have hd (q) (hq : q ∈ N.support) (he : q ∈ C.Bad) :
      ∀ᶠ r in 𝓝 q, wedge q.1 r.1 < 0 → r ∈ C.Bad := by
    obtain ⟨w,hw,he⟩ := (C.bad_iff hh ho).1 he
    have hp : 0 < C.U q := pos_of_mul_pos_right (C.same ha hq) (ha' _ le_rfl).le
    have hw' : q.2 < w := lt_of_le_of_ne hw (by rintro rfl; exact hp.not_ge he)
    exact C.tilt hh ho hb hw' (inside_spin h hs hq hw') he
  intro q hq w hw
  by_contra! he
  exact hn (spread h hs C.closed_bad hd hq ((C.bad_iff hh ho).2 ⟨w,hw,he⟩) ha)

end Gauge
end Chambers.Divisor
