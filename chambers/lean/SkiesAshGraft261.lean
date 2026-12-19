import SkiesAshNurse261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Ash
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
open Larch (Bank Proper Sap Grove)

open Larch (Price Zone Stop Floor order ordering ranked travel unharmed)
open Larch.Dent
variable {a:Price}
theorem slide (h:Floor (Nurse f) a v p y) (hθ:Bright p):∀ᶠz in 𝓝 (code p,(0:ℝ)),
    Sap v (form z.1)→0≤z.2→Graft (v.lower z.2) (form (drop v z.1 z.2)):=by
  let b:Patch×ℝ:=(code p,0)
  let V:=fun z:Patch×ℝ=>v.lower z.2
  let F:=uncurry (drop v)
  have he:V b=v:=v.back_lower
  have hh:F b=code p:=Larch.Dent.drop_zero ..
  have hf:Deck.Flow V F b:=travel v b
  have hj:0<(V b).L (form (F b)):=by rw [hh,he];exact h.act.2.2.1
  have ht:0<(F b).1.1:=by rw [hh];exact h.tree.left
  have hk:ContinuousAt (fun z:Patch×ℝ=>order (V z) (form (F z)) y) b:=by
    have hq:=hf.q;have hk:=hf.k;have hz:=hf.z
    simp only [order,Deck.B,Params.t,Basin.form];fun_prop (disch:=positivity)
  have hp:0<order (V b) (form (F b)) y:=by rw [he,hh];exact ordering h.tree h.act h.cost.range (h.cost.deep h.tree)
  have hs:ContinuousAt (fun z:Patch=>well (form z) y) (code p):=by
    have hb:1+2*(code p).1.1≠0:=h.tree.bank.ne'
    simp only [well,FourCycles.Confinement.c₁,FourCycles.Confinement.c₂,Params.t,Basin.form]
    fun_prop (disch:=positivity)
  have hc:Tendsto F (𝓝 b) (𝓝 (code p)):=hh ▸ hf.z.tendsto
  filter_upwards [hc.eventually h.tree.spring,hc.eventually (hs.eventually_lt_const (h.cost.deep h.tree)),
    hk.eventually_const_lt hp,hf.L_cont.eventually_const_lt hj,
    hc.eventually (hθ.near h.tree.toRest.toSun)] with z hs hW hO hL hr hu hx
  have hB:=hs (step_weak hu.tree (-v.adjust z.2))
  have hA:Proper (V z) (form (F z)):=⟨drop_fit hu.proper.1 z.2,
    hB.quay ⟨y,Ioo_subset_Icc_self h.cost.range,hW⟩,hL,ranked hB h.cost.range hW hO.le⟩
  refine ⟨hB,hA,hr,?_⟩
  rcases hx.eq_or_lt with hx|hx
  · rw [←hx,v.back_lower,Larch.Dent.drop_zero];exact hu.safe
  obtain ⟨w,hw⟩:=hA.install
  change ¬circuit ((V z).rf (form (F z)))
  rw [←hw.eq]
  exact unharmed hw hB (under (v.adjust_pos z.2 hx) hu)
theorem pick (h:Floor (Nurse f) a v p y) (hθ:Bright p):∃z:Patch,∃T>0, Sap v (form z) ∧ Nurse f (form z) ∧
    (∀t∈Icc 0 T,Graft (v.lower t) (form (drop v z t))) ∧ grade (form (drop v z T))<0:=by
  obtain ⟨T,hT,hh⟩:=Motion.duration (slide h hθ)
  let G:=fun z:Patch=>grade (form z)+Larch.Dent.rate (form z)*(-v.adjust T)
  have hc:ContinuousAt G (code p):=(Larch.cont h.tree.toRest.toSun).2.2.add (by unfold Larch.Dent.rate Basin.form;fun_prop)
  have he:G (code p)<0:=by
    change grade p+Larch.Dent.rate p*(-v.adjust T)<0
    rw [zero h,zero_add];exact mul_neg_of_pos_of_neg (rate_pos h.tree) (neg_neg_of_pos (v.adjust_pos T hT))
  obtain ⟨z,⟨hz,hg⟩,hu⟩:=mem_closure_iff_nhds.mp h.near _ ((continuous_fst.tendsto (code p,y)).eventually (hh.and (hc.eventually_lt_const he)))
  refine ⟨z.1,T,hT,hu.glow,hu.stay,fun t ht=>hz t ht hu.glow ht.1,?_⟩
  change grade (step (form z.1) _) <0
  rw [step_grade];exact hg
end Chambers.Skies.Median.Haven.Ash