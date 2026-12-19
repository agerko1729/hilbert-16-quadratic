import CorkDim261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet.Bowing
variable {a:Sheet}
theorem secLower (h:a.Side) (ht:t^2<4*a.Δ):a.u<r₀ a t:=by
  have hp:0<1-a.u:=sub_pos.mpr (h.un.trans one_pos)
  have hq:0<a.q*n a:=mul_pos h.good.1.1 (bound h).2.2
  have he:a.Δ=(1-a.u)*(a.q*n a):=by unfold Δ n;ring
  by_contra! hb
  unfold r₀ at hb
  have hf:(1-a.u+a.q*n a)^2≤(-t)^2:=pow_le_pow_left₀ (add_pos hp hq).le (by linarith only [hb]) 2
  linarith only [hf,ht,he,sq_nonneg (1-a.u-a.q*n a)]
theorem free (h:a.Side) (t:ℝ):∀ᶠ x in 𝓝[<] t,r₀ a x≠m a ∧ Bridge.dual (a.F x)≠0
    ∧ endAt a (r₀ a x)≠duration a:=by
  have hp:=h.good.1.1
  have hn:=h.un
  have hz:∀ᶠ x in 𝓝[<] t,a.C*(1-2*a.q)^2-a.q*(a.B+x)^2≠0:=by
    have hc:Continuous (fun x:ℝ=>a.C*(1-2*a.q)^2-a.q*(a.B+x)^2):=by fun_prop
    by_cases he:a.C*(1-2*a.q)^2-a.q*(a.B+t)^2=0
    · filter_upwards [self_mem_nhdsWithin,inclined (2*a.B+t) t] with x hx hh hn
      apply mul_ne_zero (mul_ne_zero hp.ne' (sub_ne_zero.mpr (show x<t from hx).ne)) hh
      linear_combination he - hn
    exact (hc.continuousAt.eventually_ne he).filter_mono nhdsWithin_le_nhds
  filter_upwards [inclined (rad a-m a) t,hz,inclined a.B t,
    inclined ((rad a-a.u)/(1-a.u)) t] with x hs hz hb hd
  refine ⟨?_,?_,?_⟩
  · intro he;apply hs;unfold rad r₀ at *;linarith only [he]
  · rw [a.dual]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (add_pos one_pos hp).ne' h.good.leading.ne') hb) hz
  intro he
  have hu:r₀ a x-a.u≠0:=by intro hu;unfold endAt at he;rw [hu,div_zero] at he;exact (dur h).ne he
  unfold endAt duration at he
  rw [div_eq_div_iff hu (neg_ne_zero.mpr hn.ne)] at he
  apply hd
  apply mul_right_cancel₀ (sub_pos.mpr (hn.trans one_pos)).ne'
  rw [add_mul,div_mul_cancel₀ _ (sub_pos.mpr (hn.trans one_pos)).ne',zero_mul]
  unfold rad r₀ at *;linear_combination -he
def outcome (f:Coeff):=Basin.known f ∨ gloom f ∨ Basin.snag f
theorem assessed (h:a.Side) (hd:t<0) (hj:JoinedIn U f (reverse (a.F t)))
    (hs:Jump.Shoal.Two f) (ho:(field f).cycles.encard=1) (hm:(sizes (reverse (a.F t)) 0).2≠0)
    (hh:r₀ a t≠m a) (hb:Bridge.dual (a.F t)≠0) (hx:endAt a (r₀ a t)≠duration a):outcome f:=by
  have hu: a.F t∈U:=(reverse_good _).mp hj.target_mem
  have hc: (field (reverse (a.F t))).cycles.encard=1:=Laguna.count hj ho
  have ha:(field (a.F t)).cycles.encard=1:=(congrArg Prod.fst (reverse_sizes (a.F t))).symm.trans hc
  have hi:(sizes (a.F t) 0).2≠0:=by rwa [reverse_sizes] at hm
  have hf: t^2<4*a.Δ:=by
    have he:=(occupied_focus (occupied_iff.mpr hi)).2
    rwa [(a.mark t).2.1,(a.mark t).2.2] at he
  have hn:loc a≠0:=by intro he;have hk:1-a.u=0:=congrArg Prod.fst he;linarith only [hk,h.un]
  have hv:¬Tests.At (a.F t) (loc a):=fun hp=>hn (Basin.alone hu hi ha.le _ hp)
  have hg:0<det (a.F t) (loc a):=by rw [←start];exact live _ _ _ h
  have hv':vel (a.F t) (loc a)=0:=by rw [←start];exact zero _ _ _ h
  have ht:tr (a.F t) (loc a)≠0:=fun ht=>hv ⟨hv',hg,.inl ((field_trace ..).trans ht)⟩
  rcases lt_or_gt_of_ne ht with ht|ht
  · have he:0<a.atTrace a.u t:=(mul_pos_of_neg_of_neg ht h.un).trans_eq (a.tr_point _ h.un.ne)
    exact .inl (.inr (.inl (h.cove hd.le hf he hj hm ho)))
  have he:port a (r₀ a t) 0=reverse (a.F t):=by rw [port,start]
  have hk:(sizes (reverse (a.F t)) 0).2=1:=Lagoon.one_at hj (Basin.alone hj.target_mem hm hc.le) ((Hold.reverse_base _).mpr (a.mark _).1) ho
  have hq:Crew a (r₀ a t):=⟨h,secLower h hf,hh,by unfold rad r₀;linarith only [hd],
    by unfold rad r₀;linarith only [hf],he.symm ▸ hj.target_mem,he.symm ▸ hk,
    by rwa [start],by rwa [start]⟩
  exact (hq.exit (he.symm ▸ hj) hs ho (by rwa [start]) hx).imp_left Or.inl
end Sheet.Bowing
end Chambers.Sct.Inlet
