import InletThaw261
import InletRetreat261

/-! Every strong lower-side return with positive active trace
    projects onto the connected weak lower-side region. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable {a:Sheet} {b r:ℝ}
namespace Seat
variable (h:a.Seat t) (ha:0<a.atTrace a.u t)
include h ha
theorem fallsU (hr:s<r) (hx:r≤1):a.cool t r<a.cool t s:=by
  have hc:0<a.driftU:=mul_pos (mul_pos (sub_pos.mpr h.2.1.2.1) h.1.1.1)
    (by linarith only [h.2.1.2.2,h.1.sorted.2.2])
  unfold cool
  have hu:1-r<1-s:=sub_lt_sub_left hr 1
  linarith only [mul_lt_mul_of_pos_right hu ha,
    mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hu (sub_nonneg.mpr hx) (by decide : 2≠0)) hc]
theorem earlyU (ht:0<t):∃r∈Ioo 0 1,0<a.cool t r ∧ 0<(a.ice r).atTrace a.u 0:=by
  have h₀:a.cool t 0=t:=congrArg Prod.snd (a.startU t)
  have h₁:a.cool t 1<0:=by simp [cool];exact mul_pos (sub_pos.mpr h.2.1.2.1) (add_pos one_pos h.2.1.1)
  have hc:Continuous (a.cool t):=(a.cthaw t).snd
  obtain ⟨r,hr,he⟩:=intermediate_value_Icc' zero_le_one hc.continuousOn ⟨h₁.le,by rw [h₀];exact ht.le⟩
  have hl:0<r:=hr.1.lt_of_ne (by rintro rfl;rw [h₀] at he;exact ht.ne' he)
  have hu:r<1:=hr.2.lt_of_ne (by rintro rfl;exact h₁.ne he)
  have hj:Continuous (fun s=>(a.ice s).atTrace a.u 0):=by unfold ice atTrace;fun_prop
  have hh:0<(a.ice r).atTrace a.u 0:=by rw [←he,a.transferU,he];exact mul_pos (sub_pos.mpr hu) ha
  obtain ⟨s,hs,hg⟩:=((show ∀ᶠ s in 𝓝[<] r,s∈Ioo 0 r from Ioo_mem_nhdsLT hl).and
    ((hj.continuousAt.eventually_const_lt hh).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨s,⟨hs.1,hs.2.trans hu⟩,he.symm.trans_lt (h.fallsU ha hs.2 hr.2),hg⟩
theorem hotU (hr:r∈Ico 0 1) (ht:0<a.cool t r):Hot (a.thaw t r) ∧ (a.ice r).Seat (a.cool t r):=by
  have hw:0<1-r:=sub_pos.mpr hr.2
  have hu:1-r≤1:=sub_le_self _ hr.1
  have hv:(1-r)^2≤1:=pow_le_one₀ hw.le hu
  have hq:(a.ice r).q∈Ioo 0 1:=
    ⟨mul_pos (sq_pos_of_pos hw) h.1.1.1,(mul_le_of_le_one_left h.1.1.1.le hv).trans_lt h.1.1.2⟩
  have hh:(a.ice r).Inner:=h.2.1
  have hi:=(hh.valid hq h.1.sorted.2.1)
  have hp:0<(a.ice r).atTrace a.u (a.cool t r):=by rw [a.transferU];exact mul_pos hw ha
  have hn:(a.ice r).σ (a.cool t r)<0:=by
    have he:(a.ice 0).σ (a.cool t 0)=a.σ t:=congrArg (fun z:Steps=>z.1.σ z.2) (a.startU t)
    rw [a.sweepU] at he ⊢
    have hj:=mul_pos (mul_pos (sub_pos.mpr h.2.1.2.1) h.1.1.1) (sub_pos.mpr h.1.sorted.2.2)
    linarith only [mul_le_of_le_one_left ha.le hu,mul_le_of_le_one_left hj.le hv,he,h.2.2.2]
  exact ⟨⟨hi,hh,ht,.inr ⟨hn,hp⟩⟩,hi,hh,ht.le,hn⟩
end Seat
theorem Dock.thaws (hf:Dock (a,t) f) (ha:0<a.atTrace a.u t) (hg:t∈hf.choose.1.route.seen):Bay f:=by
  have h:a.Seat t:=hf.choose
  have ht:0<t:=by obtain ⟨x,K,hK⟩:=hg;exact hK.ht.1
  obtain ⟨r,hr,hb,hU⟩:=h.earlyU ha ht
  let F:=a.thaw t
  have hc:Continuous F:=a.cthaw t
  have hd (s:ℝ) (hs:s∈Icc 0 r):Hot (F s) ∧ (a.ice s).Seat (a.cool t s):=by
    apply h.hotU ha ⟨hs.1,hs.2.trans_lt hr.2⟩
    rcases hs.2.eq_or_lt with he|he
    · rwa [he]
    exact hb.trans (h.fallsU ha he hr.2.le)
  have hm (s:ℝ) (hs:s∈Icc 0 r):Warm (F s):=by
    have hi:Warm (F 0):=by rw [show F 0=(a,t) from a.startU t];exact warm h.1 hg
    refine hi.ride hc hs.1 (fun t ht=>(hd _ ⟨ht.1,ht.2.trans hs.2⟩).1) ?_
    intro u hu he
    exact Warm.thaws he (hd _ ⟨hu.1,hu.2.trans hs.2⟩).1 ((hu.2.trans hs.2).trans_lt hr.2)
  have he:∀x∈F '' Icc 0 r,Has x:=by
    rintro _ ⟨s,hs,rfl⟩
    obtain ⟨hh,hk⟩:=hd _ hs
    have hw:=hm _ hs
    have hU:0<(a.ice s).atTrace a.u (a.cool t s):=by rw [a.transferU];exact mul_pos (sub_pos.mpr (hs.2.trans_lt hr.2)) ha
    exact ⟨hk,hk.supports (hw.span hh) (hw.seen hh) hU⟩
  have hr':r∈Icc 0 r:=⟨hr.1.le,le_rfl⟩
  have hu:Dock (a.ice r,a.cool t r) f:=hf.transfer (isPreconnected_Icc.image F hc.continuousOn)
    he ⟨0,⟨le_rfl,hr.1.le⟩,a.startU t⟩ ⟨r,hr',rfl⟩
  exact hu.land ((hm _ hr').seen (hd _ hr').1) hU
end Sheet
end Chambers.Sct.Inlet
