import SkiesJetFloors261
import SkiesJetStraight261

/-! Compactness at the two algebraic exits of the
finite-sector comparison. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Jet.Patch
variable {p d D:ℝ} {x:Patch} {A:Set Patch} {f g:Patch→ℝ}
theorem holds (hx:x∈closure A) (hf:ContinuousAt f x) (hg:ContinuousAt g x)
    (hh:∀y∈A,f y≤g y):f x≤g x:=by
  by_contra! hn
  obtain ⟨t,ht,hq⟩:=((mem_closure_iff_frequently.mp hx).and_eventually (hg.eventually_lt hf hn)).exists
  exact hq.not_ge (hh t ht)
theorem bounded (hd:0<d) (hg:∀x∈A,Range p d D x):IsCompact (closure A):=by
  let c:=cap p d D
  have hm:A⊆Icc 0 c ×ˢ Icc 0 c ×ˢ Icc 0 c:=by
    intro y hy
    have h:=hg _ hy
    obtain ⟨_,ha,hv,_⟩:=h.bounds hd
    have hh:=zero_lt_one.trans h.gap
    exact ⟨⟨(hh.trans h.outer).le,ha⟩,⟨hh.le,h.outer.le.trans ha⟩,⟨h.side.le,hv⟩⟩
  exact ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).of_isClosed_subset
    isClosed_closure (closure_minimal hm (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)))
theorem enclosure (hd:0<d) (hg:∀x∈A,Range p d D x) (hx:x∈closure A):Base p x:=by
  obtain ⟨w,hw⟩:=(mem_closure_iff_frequently.mp hx).exists
  have hu:=hg _ hw
  have hb:1+floorB p d D≤x.2.1:=holds hx continuousAt_const continuousAt_snd.fst (fun y hy=>((hg y hy).floors hd).2.2)
  have hv:floorV p d D≤x.2.2:=holds hx continuousAt_const continuousAt_snd.snd (fun y hy=>((hg y hy).bounds hd).2.2.2)
  have ha:x.2.1+1≤x.1:=holds hx (continuousAt_snd.fst.add continuousAt_const) continuousAt_fst
    (fun y hy=>(Table.clearance (hg y hy).toTerrain.toBase.aligned).le)
  have ht:Continuous (h p):=by unfold h;fun_prop
  obtain ⟨hi,hj,_⟩:=hu.floors hd
  exact ⟨hu.power,by linarith only [hb,hj],by linarith only [ha],hi.trans_le hv,
    holds hx continuousAt_snd.fst ht.continuousAt (fun y hy=>(hg y hy).time)⟩

def mark (p:ℝ) (x:Patch):=1-(p+1)*z x-z x/(x.2.2+1)
theorem Base.formulas (hx:Base p x) :
    ContDiffAt ℝ 1 (L p) x ∧ ContDiffAt ℝ 1 (mark p) x ∧ ContDiffAt ℝ 1 (box p) x ∧
    ContDiffAt ℝ 1 (depth p) x ∧ ContDiffAt ℝ 1 (room p) x ∧ ContDiffAt ℝ 1 (size p) x ∧
    ContDiffAt ℝ 1 (Patch.time p) x:=by
  have hr:2*p+3≠0:=hx.table.rpos.ne'
  have hv:V x≠0:=hx.table.Vpos.ne'
  have hp:x.2.1≠0:=hx.table.big.ne'
  have hc:x.2.2+1≠0:=hx.table.cpos.ne'
  have ht:0<h p x:=hx.table.hp
  have hu:0<h p x-1:=hx.table.Hpos
  have hh:ContDiffAt ℝ 1 (h p) x:=by unfold h;fun_prop
  have hi:ContDiffAt ℝ 1 V x:=by unfold V;fun_prop
  have hj:ContDiffAt ℝ 1 (lam p) x:=(hh.sub contDiffAt_const).div hi hv
  have hl:ContDiffAt ℝ 1 (L p) x:=by unfold L S;fun_prop (disch:=assumption)
  have hm:ContDiffAt ℝ 1 (high p) x:=by
    have ha:ContDiffAt ℝ 1 (fun y:Patch=>y.2.1^(2*p)) x:=contDiffAt_snd.fst.rpow_const_of_ne hp
    unfold high primitive W4 S T;fun_prop
  have hn:ContDiffAt ℝ 1 (low p) x:=by unfold low primitive W4 S T;fun_prop
  refine ⟨hl,?_,?_,(hj.pow 2).mul (hm.sub hn),(hj.pow 2).neg.mul hm,?_,?_⟩
  · unfold mark z;fun_prop (disch:=assumption)
  · unfold box U;fun_prop (disch:=positivity)
  · unfold size;fun_prop (disch:=positivity)
  unfold Patch.time;fun_prop
end Chambers.Skies.Median.Jet.Patch