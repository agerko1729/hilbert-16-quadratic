import KeelRoof261
import KeelBound261
import KeelChoose261
import KeelSteer261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Keel
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}

open ChamberTimeIntegral (Column)
theorem space (k:Peak v a) (ha:0<(decode v).α) (hx:Unit a v x):Room v:=by
  apply Inlet.Basin.clearance k.well.mode (need k ha hx)
  obtain ⟨hz,he⟩:=hx
  rw [dr_eq (k.at_hit hz).differentiableAt,delta_eq hz.ray k.eval,sub_eq_zero] at he
  obtain ⟨G,_,hr⟩:=hz.ray.orbit k.eval hz.fix
  exact (Chambers.Return.neutral_iff_return _).mpr ⟨_,_,_,hr,he⟩
theorem Roof.rise (h:Roof f u) (hi:v∈ridge f u) (ht:Fade.start v.1.1<v.2.1)
    (k:Peak v a) (ha:0<(decode v).α) (hx:Inner a v x):
    ∃ X:Column,0<X.A ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),Settle f (walk v X t):=by
  have hb:2<v.2.1:=(Fade.above k.q k.well.bound.1.2.1).trans ht
  have hf:=h.toBlocked
  have hq:=h.fixed.other (h.skeleton hi).1
  have ho:=h.settle hi
  by_cases hh:Follows a v x
  · obtain ⟨σ,hσ,hp⟩:=Cusp.choose k hf ho
    obtain ⟨X,hX⟩:=free_heading k ha hq hx.1 (hh.clear k hb.le hx.1.1) hσ
    have hd:Part.Safety (Cusp.Sign a σ) f a v (vector X):=⟨.inl ha,hX.wet,space k ha hx.1,hX.clear,Cusp.shield k hq ha hb.le hx hh hσ hX.pressure⟩
    exact ⟨X,hX.gain,hp.approach hf hd k hb⟩
  have he:∃ X,Heading v a x 1 X:=by
    by_cases hi:circuit (F v)
    · exact loop_heading k ha hx.1 hi
    exact free_heading k ha hq hx.1 hi (.inl rfl)
  obtain ⟨X,hX⟩:=he
  have hd:Safety f a v (vector X):=⟨.inl ha,hX.wet,space k ha hx.1,hX.clear,shield_inner k hf hq ha hx hh (by simpa using hX.pressure)⟩
  exact ⟨X,hX.gain,ho.approach hf hd k hb⟩


theorem Roof.impossible (h:Roof f u):False:=by
  obtain ⟨v,hv,hM⟩:=h.compact.exists_isMaxOn h.present (show Continuous (fun v:Site=>v.2.1) by fun_prop).continuousOn
  obtain ⟨w,hw⟩:=h.entry
  have he: w.1=v.1:=hw.1.symm.trans (h.skeleton hv).1
  have ht:Fade.start v.1.1<v.2.1:=by
    rw [←he]
    exact ((Fade.star hw.2.well.mode.1 hw.2.well.mode.2.2.1).mp (h.pressure hw).1.2.2.2.2.1).trans_le (hM (subset_closure hw))
  obtain ⟨a,k⟩:=Shoal.peak (h.well hv) (h.excess hv)
  obtain ⟨ha,x,hx⟩:=h.strong hv ht k
  obtain ⟨X,hA,hh⟩:=h.rise hv ht k ha hx
  obtain ⟨t,ht,hf⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),0<t from eventually_mem_nhdsWithin).and hh).exists
  have he:v.2.1<(walk v X t).2.1:=lt_add_of_pos_right _ (mul_pos ht hA)
  obtain ⟨r,⟨hr,hj⟩,ht⟩:=(hf.and_eventually (continuousAt_snd.fst.eventually_const_lt he)).exists
  obtain ⟨s,hs,hb,hk⟩:=h.toBlocked.ever hj.1 hj.2
  have hg:(walk v X t).1=v.1:=by simp [walk,vector]
  have hn:s∈zone f u:=⟨(h.skeleton hv).1.trans (hs.trans (hr.trans hg)).symm,hk⟩
  exact (ht.trans_eq hb.symm).not_ge (hM (subset_closure hn))
theorem trace_access (hi:Initial v) (hk:Fixed v) (hj:JoinedIn U f (F v)) (ho:(field f).cycles.encard=1):Exit f:=by
  by_contra hn
  have h:Blocked f:=⟨ho,hn⟩
  obtain ⟨w,hw,_,hh⟩:=h.ever hi hj
  exact (show Roof f v from ⟨h,hk,⟨w,hw.symm,hh⟩⟩).impossible
theorem Snag (h:Inlet.Basin.snag f) (ho:(field f).cycles.encard=1):Exit (reverse f):=by
  obtain ⟨v,hv,hb,hw,hj⟩:=h
  exact trace_access (first hb hw) hv hj ((congrArg Prod.fst (reverse_sizes f)).trans ho)
end Chambers.Sct.Jump.Shoal.Keel
