import SkiesLarchCost261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Larch
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)

open Birch (moss_reg width_reg moss moss_eq)
variable {a:Price} {P:Params→Prop}
theorem cont (h:Sun p):ContinuousAt (fun z:Patch=>(form z).α) (code p) ∧
    ContinuousAt (fun z:Patch=>(form z).β) (code p)∧ContinuousAt (fun z:Patch=>grade (form z)) (code p):=by
  have ht:1+2*(code p).1.1≠0:=h.bank.ne'
  have hk:1-(code p).1.1≠0:=h.k_pos.ne'
  have hh:0<(code p).2.1:=h.pos
  simp only [grade,Shelf.power,Shelf.red,Params.θ,Params.α,Params.β,Params.R,Params.xNull_eq,Params.t,Params.k,Basin.form]
  refine ⟨?_,?_,?_⟩ <;> fun_prop (disch:=positivity)
theorem order_ct (h:Sun p) (v:Deck) (y:ℝ):ContinuousAt (fun z:Zone=>order v (form z.1) z.2) (code p,y):=by
  have ht:1+2*(code p,y).1.1.1≠0:=h.bank.ne'
  unfold order Params.t Basin.form;fun_prop (disch:=exact ht)
theorem floor (h:Stop P a v p x):∃u y,Floor P a v u y:=by
  let S:=strip P a v p.A
  have hp:(code p,x)∈closure S:=subset_closure ⟨le_rfl,h⟩
  have hc:IsCompact (closure S):=compact_strip h.glow.proper.1 p.A
  obtain ⟨z,hz,hm⟩:=hc.exists_isMinOn ⟨_,hp⟩ (show Continuous (fun z:Zone=>z.1.2.1) by fun_prop).continuousOn
  let u:=form z.1
  let y:=z.2
  have least (r) (w) (ha:Stop P a v r w):u.A≤r.A:=by
    rcases le_total r.A p.A with hi|hi
    · exact hm (subset_closure (show (code r,w)∈S from ⟨hi,ha⟩))
    exact (hm hp).trans hi
  obtain ⟨b,hb,hj⟩:=mem_closure_iff_seq_limit.mp hz
  let t:=fun n=>form (b n).1
  let c:=fun n=>(b n).2
  have hw(n):Stop P a v (t n) (c n):=(hb n).2
  have hl(n):Bank (t n):=(hw n).glow.tree
  have hv:Tendsto (fun n=>code (t n)) atTop (𝓝 (code u)):=hj.fst_nhds
  have ht:Tendsto c atTop (𝓝 y):=hj.snd_nhds
  have hg:v.fit u:=⟨tendsto_nhds_unique
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n=>(hw n ).glow.proper.1.1)) hv.fst_nhds.fst_nhds,
    tendsto_nhds_unique (tendsto_const_nhds.congr' (Eventually.of_forall fun n=>(hw n ).glow.proper.1.2)) hv.fst_nhds.snd_nhds⟩
  have hy:a.foot≤y:=ge_of_tendsto ht (Eventually.of_forall fun n=>(hw n).cost.above)
  have hY:=a.pos.trans_le hy
  have ha:1≤u.A:=ge_of_tendsto hv.snd_nhds.fst_nhds (Eventually.of_forall fun n=>(hl n).tall.le)
  have hq:u.q=p.q:=hg.1.symm.trans h.glow.proper.1.1
  have hC:u.C=p.C:=hg.2.symm.trans h.glow.proper.1.2
  have hs:Sun u:=⟨zero_lt_one.trans_le ha,hq.symm ▸ h.glow.tree.left,hq.symm ▸ h.glow.tree.right,hC.symm ▸ h.glow.tree.down,
    by rw [Params.k,hq,hC];exact h.glow.tree.gap⟩
  have hθ:u.θ=p.θ:=by simp only [Params.θ,Params.k,hq,hC]
  have hi:Angle u:=by unfold Angle;rw [hθ,hq];exact h.glow.angle
  have hk:=cont hs
  have he:u.α=0:=tendsto_nhds_unique (hk.1.tendsto.comp hv)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n=>(hl n).pole.symm))
  have hu:u.θ≤u.β:=by
    apply ge_of_tendsto (hk.2.1.tendsto.comp hv)
    refine Eventually.of_forall fun n=>?_
    rw [show u.θ=(t n).θ by simp only [Params.θ,Params.k,←hg.1,←hg.2,←(hw n ).glow.proper.1.1,←(hw n ).glow.proper.1.2]]
    exact (hw n).glow.surplus.le
  have hG:Tendsto (fun n=>grade (t n)) atTop (𝓝 (grade u)):=hk.2.2.tendsto.comp hv
  have hR:0≤grade u:=ge_of_tendsto hG (Eventually.of_forall fun n=>(hw n).glow.rise.le)
  have hA:0<u.β:=by
    rcases hi with hi|hi
    swap; exact hi.1.trans_le hu
    have hp:0≤u.β:=ge_of_tendsto (hk.2.1.tendsto.comp hv) (Eventually.of_forall fun n=>(hl n).away.le)
    apply hp.lt_of_ne
    intro ho
    have hj:Shelf.red u u.A u.e=0:=by
      unfold Shelf.red;rw [u.interpolate_e hs.pos hs.bank.ne',he,←ho];ring
    unfold grade Shelf.power at hR;rw [hj,mul_zero,zero_add] at hR
    exact (mul_neg_of_pos_of_neg (mul_pos hs.k_pos (sq_pos_of_pos (add_pos zero_lt_one hs.pos))) hi).not_ge hR
  have hr:=Birch.rest hs ha he hA
  have hwide:Tendsto (fun n=>X (t n)^6) atTop (𝓝 (X u^6)):=((width_reg (code u)).continuousAt.tendsto.comp hv).pow 6
  have hh:moss u y≤a.rain*X u^6:=le_of_tendsto_of_tendsto
     ((moss_reg hs hY).continuousAt.tendsto.comp (hv.prodMk_nhds ht)) (tendsto_const_nhds.mul hwide)
     (Eventually.of_forall fun n=>(div_le_iff₀ (pow_pos (hl n).broad 6)).mp (hw n).cost.rain)
  have hM:moss u y≤0:=hh.trans (mul_nonpos_of_nonpos_of_nonneg a.wet.le (by positivity))
  have hlow:y<1:=by
    apply (le_of_tendsto ht (Eventually.of_forall fun n=>(hw n).cost.low.le)).lt_of_ne
    intro hh
    rw [hh,moss,sub_self,zero_mul,sub_zero,Shelf.red,u.interpolate_e hr.pos hr.bank.ne',hr.pole] at hM
    linarith only [hr.away,hM]
  have hW:well u y≤0:=by
    rw [moss_eq hr hY];exact mul_nonpos_of_nonneg_of_nonpos (mul_pos (add_pos hs.pos hY) (sq_pos_of_pos hY)).le hM
  have hB:=shadow_pos hr hu ⟨hY,hlow⟩ hW
  have hE:Bank u:=⟨hr,hB⟩
  have hS:Cost a u y:=⟨hy,hlow,(div_le_iff₀ (pow_pos hB 6)).mpr hh⟩
  have hn:v.L u≠0:=hi.elim (fun hv=>intact v u hg hE hv hR) (fun hv=>Birch.intact v u hg (hE.cool hv.1 hv.2))
  have hrank:0≤order v u y:=ge_of_tendsto ((order_ct hs v y).tendsto.comp (hv.prodMk_nhds ht))
    (Eventually.of_forall fun n=>(ordering (hl n) (hw n).glow.proper (hw n).cost.range ((hw n).cost.deep (hl n))).le)
  have hd:0≤v.L u:=ge_of_tendsto (v.L_cont.continuousAt.tendsto.comp hv)
    (Eventually.of_forall fun n=>(hw n ).glow.proper.2.2.1.le)
  exact ⟨u,y,hS,hE,⟨hg,hE.quay (hS.opens hE),hd.lt_of_ne hn.symm,ranked hE hS.range (hS.deep hE) hrank⟩,
    hR,hi,least,closure_mono (fun _ h=>h.2) hz⟩
end Chambers.Skies.Median.Haven.Larch