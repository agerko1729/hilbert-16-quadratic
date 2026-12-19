import WakeDay261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Wake
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {w:Site→Plane} {x y z:ℝ} {c:Knot v}

open Inlet (Sheet)
variable {a:Sheet} {p:Params}

open Keel (valueS tilt)
theorem remote (h:Day f u) (ho:One f) (hn:¬Reached f) (ht:Fade.start u.1.1<u.2.1)
    (hu:Reed.cutoff u.1<u.2.1):False:=by
  let S:Set Site:={z|z.1=u.1 ∧ z.2.1=u.2.1 ∧ Day f z}
  have hs:u∈S:=⟨rfl,rfl,h⟩
  have hc:IsCompact (closure S):=compact (q:=u.1.1) (C:=u.1.2) (A:=u.2.1)
    (fun _ hw=>⟨congrArg Prod.fst hw.1,(congrArg Prod.snd hw.1).le,hw.2.1.le,hw.2.2.1⟩)
  obtain ⟨v,hv,hM⟩:=hc.exists_isMaxOn ⟨u,subset_closure hs⟩ (show Continuous (fun v:Site=>v.2.2.1) by fun_prop).continuousOn
  have hh:=mem_closure_iff_frequently.mp hv
  obtain ⟨h₁,ha,h₂⟩:=time h ho hn ht (hh.mono (fun _ hz=>⟨hz.1,hz.2.1.ge,hz.2.2⟩))
  have he:v.2.1=u.2.1:=(carry (hh.mono fun _ hz=>hz.2.1.le) continuousAt_snd.fst continuousAt_const).antisymm ha
  have hi:¬circuit (F v):=by
    obtain ⟨w,k⟩:=h₂.water.peak
    intro hi
    obtain ⟨c,p,hp⟩:=Keel.panel k h₂.high.le hi
    exact Keel.excludes k p hp (.inl ⟨rfl,h₂.water.weak⟩) (follows k h₂.water.weak (positive k h₂.water.weak h₂.score) ho h₂.see)
  obtain ⟨t,ht,hs,hj,hg⟩:=climb h₂.water h₂.see ho hi (.inr (by rwa [h₁,he]))
  have hx:tilt v t∈S:=⟨h₁,he,hs,hj,h₂.score.trans hg⟩
  exact (lt_add_of_pos_right v.2.2.1 ht).not_ge (hM (subset_closure hx))
theorem bounded (h:Day f u) (ho:One f) (hn:¬Reached f) (ht:Fade.start u.1.1<u.2.1):False:=by
  let S:Set Site:={z|z.1=u.1 ∧ u.2.1≤z.2.1 ∧ Day f z}
  have hs:u∈S:=⟨rfl,le_rfl,h⟩
  have hc:IsCompact (closure S):=by
    apply compact (q:=u.1.1) (C:=u.1.2) (A:=Reed.cutoff u.1)
    rintro z ⟨hz,ha,hd⟩
    refine ⟨congrArg Prod.fst hz,(congrArg Prod.snd hz).le,?_,hd.1⟩
    rw [←hz];exact le_of_not_gt (remote hd ho hn (by rw [hz];exact ht.trans_le ha))
  obtain ⟨v,hv,hM⟩:=hc.exists_isMaxOn ⟨u,subset_closure hs⟩ (show Continuous (fun v:Site=>v.2.1) by fun_prop).continuousOn
  obtain ⟨h₁,ha,h₂⟩:=time h ho hn ht (mem_closure_iff_frequently.mp hv)
  obtain ⟨z,hz,he,hd⟩:=advanced h₂.water ho h₂.see h₂.score h₂.high.le
  have hh:z∈S:=⟨hz.trans h₁,ha.trans he.le,hd⟩
  exact he.not_ge (hM (subset_closure hh))
theorem sunrise (h:Day f u) (ho:One f):Reached f:=by
  by_contra hn
  have ht:Fade.start u.1.1≤u.2.1:=le_of_not_gt fun hi=>hn ⟨_,h,.inl hi⟩
  have ha:2<u.2.1:=(Fade.above h.1.high.mode.2.2.1 h.1.high.bound.1.2.1).trans_le ht
  obtain ⟨z,hz,he,hd⟩:=advanced h.1.toWater ho h.2.1 h.2.2 ha.le
  exact bounded hd ho hn (by rw [hz];exact ht.trans_lt he)
theorem dim (h:Water v) (ho:One f) (he:See f v) (ha:v.2.1<Fade.start v.1.1) (hs:valueS v=0):Reached f:=by
  obtain ⟨t,ht,hu,hh,hg⟩:=climb h he ho (still h he ho ha.le hs) (.inl ha)
  exact ⟨_,⟨hu,hh,hs.symm.trans_lt hg⟩,.inl ha⟩
theorem Reached.dusk (he:Reached (reverse f)):Sheet.Dusk f:=by
  obtain ⟨_,⟨hs,hj,hg⟩,hh⟩:=he
  exact Wake.dusk hs hj hg hh
end Chambers.Sct.Jump.Shoal.Wake
