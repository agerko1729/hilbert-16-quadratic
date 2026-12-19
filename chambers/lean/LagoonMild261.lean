import LagoonFreeze261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon
open Node.Elliptic (falling)
theorem falling_near (h : falling f) (hs:Port f) :
    ∀ᶠ g in 𝓝 f, vel g 0=0 → falling g := by
  have hl := hs.hl
  obtain ⟨b,hb,hbij⟩ := Zeros.exists_bijections hl hs.simple
  have hh : ∀ᶠ g in 𝓝 f, ∀ p ∈ zeros f, p ≠ 0 → tr g (b p g)<0 := by
    apply (Zeros.finite hl hs.simple).eventually_all.mpr
    intro p hp
    by_cases he : p=0
    · exact Eventually.of_forall fun _ hn => (hn he).elim
    have hc := (continuousAt_id.prodMk (hb p hp).continuous).tendsto
    rw [(hb p hp).start] at hc
    exact (hc.eventually (Zeros.tr_continuous.continuousAt.eventually_lt_const
      (h p hp he))).mono fun _ h _ => h
  have ht := (continuous_id.prodMk continuous_const : Continuous (fun g : Coeff => (g,(0:Plane)))).tendsto f
  filter_upwards [hh,hbij,ht.eventually (hb 0 hs.rotor.base).unique] with g hh hb he hg p hp hn
  obtain ⟨q,hq,rfl⟩ := hb.2.2 hp
  exact hh q hq (by rintro rfl;exact hn (he hg))


theorem Port.falling (h:Port f) (he:Sector f) (ht:tr f 0=0) (hk:falling f):Thin f:=by
  have hv:Tendsto (bias f) (𝓝[>] (0:ℝ)) (𝓝 f):=by simpa only [one_mul] using bias_limit f 1
  filter_upwards [self_mem_nhdsWithin,hv.eventually (Zeros.simple_persists h.hl h.simple),
    hv.eventually (he.near h.inf),hv.eventually (nearby h.hl h.simple h.positive),
    hv.eventually (falling_near hk h),hv.eventually h.uniform] with d hd hs hi hh hk hu
  have he:=(h.rotor.biased d).base
  have hp:0≤tr (bias f d) 0:=by rw [bias_tr,ht,zero_add];exact (mul_pos two_pos hd).le
  obtain ⟨ha,hb⟩:=hi.opposed he hp (hk he)
  have hn:=hb.no_neutral (hu he).around
  have hz:=(field_eval _ _).trans he
  have hv:noPair (bias f d):=fun _ hi _ hj=>ha ⟨Return.orbit_isolated hn hi.1,hz,hi.2⟩ ⟨Return.orbit_isolated hn hj.1,hz,hj.2⟩
  exact ⟨leading_of_good_infinity hi.infty.1,hs,hh.2,fun hf=>hf.self_of_nhds (by simpa only [tilt_base] using hv)⟩
end Lagoon

namespace Sheet
variable (a:Sheet)
def Mild:=a.Valid ∧ a.Inner ∧ (a.Falling 0 ∨ a.atTrace a.u 0<0 ∧ a.atTrace a.v 0<0)
def clear:=a.Valid ∧ a.Inner ∧ Hopf.Clean (a.F 0) 0 ∧ a.sign<0
def aimed (f:Coeff):=Hopf.approaches f (a.F 0)
def stepLow:=(1+a.q)*(1+a.u)/a.q-a.v
theorem cut_lower (h:a.q≠0):a.atTrace a.u 0=(1-a.u)*a.q*(a.stepLow-a.w):=by
  rw [rateU];unfold Ux stepLow;field_simp;ring
variable {a}
theorem Mild.upper (h:a.Mild) (hs:0≤a.σ 0):a.w<a.W:=by
  have ht:a.atTrace a.v 0<0:=by
    rcases h.2.2 with (h|h)|h
    · exact h.2
    · exact (h.1.not_ge hs).elim
    exact h.2
  rw [a.lift_trace h.1.1.1.ne'] at ht
  exact sub_neg.mp (neg_of_mul_neg_right ht (mul_pos (sub_pos.mpr h.2.1.2.2) h.1.1.1).le)
theorem Mild.lower (h:a.Mild) (hs:a.σ 0≤0):a.stepLow<a.w:=by
  have ht:a.atTrace a.u 0<0:=by
    rcases h.2.2 with (h|h)|h
    · exact (h.1.not_ge hs).elim
    · exact h.2
    exact h.1
  rw [a.cut_lower h.1.1.1.ne'] at ht
  exact sub_neg.mp (neg_of_mul_neg_right ht (mul_pos (sub_pos.mpr h.2.1.2.1) h.1.1.1).le)
theorem Mild.negative (h:a.Mild):a.sign<0:=by
  rcases le_or_gt 0 (a.σ 0) with hs|hs
  · have hh:a.Frame:=⟨h.1.1,h.2.1,hs⟩
    exact ((hh.level a.W).climb (h.2.1.2.2.trans h.1.sorted.2.1) (h.upper hs)).trans ((hh.level a.W).weak rfl)
  by_contra! he
  have hh:=h.2.1.blaze h.1 hs he
  have hk:0≤a.atTrace a.u 0:=by
    rw [rateU]
    exact mul_nonneg (sub_pos.mpr h.2.1.2.1).le (hh.1.data ⟨hh.2.1.le,hh.2.2⟩).2.1
  rw [a.cut_lower h.1.1.1.ne'] at hk
  exact (mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr h.2.1.2.1) h.1.1.1) (sub_neg.mpr (h.lower hs.le))).not_ge hk
theorem Mild.clear (h:a.Mild):a.clear:=by
  have hi:=h.2.1
  have v:=h.1
  refine ⟨v,hi,?_,h.negative⟩
  rcases h.2.2 with hh|⟨hu,hv⟩
  · exact hh.clean v hi h.negative
  have hr:=v.harbor hi.1
  apply Lagoon.Thin.clean _ hr (a.mark 0).2.1 (v.attracts h.negative)
  apply hr.falling (v.range _).sector (a.mark 0).2.1
  have hc:=hi.2.2.trans v.sorted.2.1
  have hw:a.atTrace a.w 0<0:=by
    rw [atTrace,add_zero];exact mul_neg_of_neg_of_pos (sub_neg.mpr hc) (a.highW v hi)
  intro p he hn
  have hw':=(a.read he).2.symm
  have hj:=v.root he
  simp only [poles,mem_insert_iff,mem_singleton_iff] at hj
  rcases hj with e|e|e|e <;>rw [e] at hw'
  · exfalso;apply hn;rw [hw'];ext <;>simp [point]
  · rw [hw'];exact saddle_neg hi.1 hu
  · rw [hw'];exact saddle_neg (one_pos.trans hi.2.2) hv
  rw [hw'];exact saddle_neg (one_pos.trans hc) hw
end Sheet
end Chambers.Sct.Inlet
