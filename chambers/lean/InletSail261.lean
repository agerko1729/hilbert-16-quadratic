import InletScale261

/-! Strict polynomial estimates at zero secant velocity
    extend uniformly into a positive collar. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable {a:Sheet} {i c:ℝ}
theorem Sea.near (h:a.Sea c i):∀ᶠ s in 𝓝 i,a.Sea c s:=by
  obtain ⟨hc,hu,hv,hn,hm,hx⟩:=h
  have cn:Continuous (fun s=>a.nk s):=by unfold nk;fun_prop
  have cm:Continuous (fun s=>a.mk s a.u):=by unfold mk φ pk bk;fun_prop
  filter_upwards [Ioo_mem_nhds hu hv,cn.continuousAt.eventually_const_lt hn,cm.continuousAt.eventually_const_lt hm,
    isCompact_Icc.eventually_forall_of_forall_eventually (P:=fun s x=>0<a.φ s x ∧ 0<a.pk s x ∧
      (a.wk s*a.φ s x<a.mk s x*(s-x) ∨ 2*a.dk s<x-a.u) ∧
      a.bk s*(x-s)^2+a.φ s x*(x-s)<c*a.ck s*a.dk s ∧
      a.wk s*(a.φ s x)^2 < 4*(c*a.ck s)*a.dk s*(a.mk s x+a.pk s x*a.dk s)) (by
      intro x hs
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩:=hx x hs
      have cu:Continuous (fun z:Plane=>a.φ z.1 z.2):=by unfold φ;fun_prop
      have cv:Continuous (fun z:Plane=>a.pk z.1 z.2):=by unfold pk bk;fun_prop
      have cw:Continuous (fun z:Plane=>a.mk z.1 z.2):=by unfold mk;fun_prop
      have cd:Continuous (fun z:Plane=>a.dk z.1):=by unfold dk;fun_prop
      have cc:Continuous (fun z:Plane=>c*a.ck z.1):=by unfold ck;fun_prop
      have cb:Continuous (fun z:Plane=>a.bk z.1):=by unfold bk;fun_prop
      have ct:Continuous (fun z:Plane=>a.wk z.1):=by unfold wk;fun_prop
      have ce:Continuous (fun z:Plane=>z.2-z.1):=by fun_prop
      refine ((cu.tendsto (i,x)).eventually_const_lt h₁).and (((cv.tendsto (i,x)).eventually_const_lt h₂).and
        (Eventually.and ?_ (Eventually.and ?_ ?_)))
      · rcases h₃ with he|he
        · exact ((ct.mul cu).continuousAt.eventually_lt (cw.mul (continuous_fst.sub continuous_snd)).continuousAt he).mono (fun _ h=>.inl h)
        exact ((continuous_const.mul cd).continuousAt.eventually_lt (continuous_snd.sub continuous_const).continuousAt he).mono (fun _ h=>.inr h)
      · exact ((cb.mul (ce.pow 2)).add (cu.mul ce)).continuousAt.eventually_lt (cc.mul cd).continuousAt h₄
      exact (ct.mul (cu.pow 2)).continuousAt.eventually_lt
        (((continuous_const.mul cc).mul cd).mul (cw.add (cv.mul cd))).continuousAt h₅)] with s hs hn hm hx
  exact ⟨hc,hs.1,hs.2,hn,hm,hx⟩
theorem still (hu:0<a.u) (hq:a.q∈Ioo 0 1) (hi:i∈Ioo a.u a.v) (he:a.wk i=0):
    ∃c,a.Sea c i:=by
  have hl:=hu.trans hi.1
  have hv:=hl.trans hi.2
  have hd:=sub_pos.mpr hi.1
  have hw:=sub_pos.mpr hi.2
  have hr:a.nk i*(i-a.u)=a.u*(a.v-i):=by unfold nk wk at *;linarith only [he]
  have hn:0<a.nk i:=pos_of_mul_pos_left (hr.symm ▸ mul_pos hu hw) hd.le
  have hn':a.nk i< i:=by unfold nk;linarith only [mul_pos hq.1 hw]
  have hD:0<a.dk i:=div_pos hd (by norm_num)
  have hC:0<a.ck i:=mul_pos (mul_pos two_pos (sq_pos_of_pos hl)) hw
  have hf (x:ℝ) (hx:a.u≤x):0<a.φ i x:=by
    unfold φ
    linarith only [hr,mul_nonneg hn.le (sub_nonneg.mpr hx),mul_pos hw (add_pos hl hd)]
  have hP (x:ℝ) (hx:a.u≤x):0<a.pk i x:=by
    have hh:0<2*i-(1+a.q)*a.nk i:=by linarith only [hn',mul_pos hn (sub_pos.mpr hq.2)]
    unfold pk bk
    linarith only [mul_pos hv hh,mul_pos (mul_pos (add_pos two_pos hq.1) hn) (hu.trans_le hx)]
  have hm:0<a.mk i a.u:=by unfold mk;linarith only [mul_pos (hf a.u le_rfl) (add_pos hu hn)]
  let f:=fun x:ℝ=>a.bk i*(x-i)^2+a.φ i x*(x-i)
  have cf:Continuous f:=by unfold f φ;fun_prop
  obtain ⟨s,hs⟩:=isCompact_Icc.bddAbove_image (K:=Icc a.u a.v) cf.continuousOn
  let c:=(|s|+1)/(a.ck i*a.dk i)
  have hc:0<c:=div_pos (by positivity) (mul_pos hC hD)
  have hh:s<c*a.ck i*a.dk i:=by rw [mul_assoc,show c*(a.ck i*a.dk i)=|s|+1 from div_mul_cancel₀ _ (mul_pos hC hD).ne'];linarith only [le_abs_self s]
  refine ⟨c,hc,hi.1,hi.2,hn,hm,?_⟩
  intro x hx
  have hg:=a.valley i x hx (hi.1.trans hi.2) hm hn (by simp [he])
  rw [he,mul_zero] at hg
  have hp:=hP x hx.1
  rw [he,zero_mul,zero_mul]
  refine ⟨hf x hx.1,hp,?_,(hs (mem_image_of_mem f hx)).trans_lt hh,?_⟩
  · rcases lt_or_ge x i with h|h
    · exact .inl (mul_pos (hg.2 (h.trans hi.2)) (sub_pos.mpr h))
    right;unfold dk;linarith only [h,hi.1]
  exact mul_pos (by positivity) (add_pos_of_nonneg_of_pos hg.1 (mul_pos hp hD))
end Sheet
end Chambers.Sct.Inlet
