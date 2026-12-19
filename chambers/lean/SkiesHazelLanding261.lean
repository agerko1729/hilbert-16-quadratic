import SkiesHazelPeak261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Hazel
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

variable {m:Plane} {I J L R:ℝ}
open FourCycles FourCycles.One.Stable
open FourCycles.Confinement (disk_return horiz)
open Vale (Core Under)

variable {b:ℝ}

open Sycamore (Twin Plot Banked Pass)
variable {g:ℝ→Params} {t s:ℝ} {n:ℝ→Plane}

variable {r u:ℝ}

variable {d:ℝ}

open Holly (Span Vessel Band Touch)
open Ash.March (matchAt)

theorem shear_ne (hv:v.fit p) (h:Span p):v.left≠0:=by
  intro he
  have hq:=v.tilt
  have hk:0<1-v.q:=by rw [hv.1];exact h.k_pos
  have hK:v.K=(1+v.q)/(2*v.q):=by apply (eq_div_iff (by positivity)).mpr;unfold Deck.left at he;linarith only [he]
  apply h.theta.ne'
  unfold Params.θ Params.k
  rw [←hv.1,←hv.2]
  field_simp [v.negative.ne]
  unfold Deck.B Deck.C
  rw [hK];field_simp;ring
theorem dock_ct (v:Deck) (h:Sun p):ContinuousAt (fun z:Patch=>(dock v (form z)).L (form z)) (code p)∧
    ContinuousAt (fun z:Patch=>(dock v (form z)).left) (code p):=by
  have he:=Ash.March.flow (z:=code p) v h
  refine ⟨he.L_cont,?_⟩
  change ContinuousAt (fun z:Patch=>1-(2*(matchAt v z).K-1)*(matchAt v z).q) _
  exact continuousAt_const.sub (((continuousAt_const.mul he.k).sub continuousAt_const).mul he.q)

namespace Peak
variable (h:Peak v f b p y)
include h
theorem area:Area p:=Area.closed h.index h.models (Eventually.of_forall fun n=>(h.covers n).1.area)
theorem fixed:p.q=v.q:=tendsto_nhds_unique h.models.fst_nhds.fst_nhds
  (tendsto_const_nhds.congr' (Eventually.of_forall fun n=>(h.covers n).2.2.2.1.symm))
theorem q:0<p.q:=h.fixed.symm ▸ v.tilt
theorem C:p.C<0:=neg_pos.mp (pos_of_mul_pos_left h.value h.area.pos.le)
theorem paid:Holly.Charge b p y:=by
  have hel:ContinuousAt (fun z:Patch×ℝ=>well (form z.1) z.2) (code p,y):=by
    have hb:=h.index.bank.ne'
    simp only [well,FourCycles.Confinement.c₁,FourCycles.Confinement.c₂,Params.t,Basin.form]
    fun_prop (disch:=assumption)
  have hb:well p y≤b:=le_of_tendsto (hel.tendsto.comp (h.models.prodMk_nhds h.pays))
    (Eventually.of_forall fun n=>(h.covers n).1.paid.2.1)
  have he:b<0:=(h.covers 0).1.paid.2.2
  have hy:y∈Icc (0:ℝ) 1:=isClosed_Icc.mem_of_tendsto h.pays
    (Eventually.of_forall fun n=>Ioo_subset_Icc_self (h.covers n).1.paid.1)
  exact ⟨Sycamore.inner h.area h.q hy (hb.trans he.le),hb,he⟩
theorem live:Mark p:=by
  have ha:=((params_cont (v:=code p) h.index h.area.pos).1.tendsto.comp h.models)
  exact ⟨h.area,tendsto_nhds_unique ha (tendsto_const_nhds.congr' (Eventually.of_forall fun i=>(h.covers i).2.1.pole.symm))⟩
theorem flat:grade p=0:=tendsto_nhds_unique ((Vale.grade_cont h.index).tendsto.comp h.models)
  (tendsto_const_nhds.congr' (Eventually.of_forall fun i=>(h.covers i).2.2.1.symm))
theorem band:Band (dock v p) p (vertex p):=by
  have hs:=Span.build (show Plot p (vertex p) from ⟨h.area,h.q,h.C,h.live.zero,h.area.pos,y,
    Ioo_subset_Icc_self h.paid.1,h.paid.2.1.trans_lt h.paid.2.2⟩)
  have hf:(dock v p).fit p:=Ash.March.ok (z:=code p) v hs.sun
  obtain ⟨hL,hV⟩:=dock_ct v hs.sun
  have h₁:0≤(dock v p).L p:=ge_of_tendsto (hL.tendsto.comp h.models) (Eventually.of_forall fun i=>(h.covers i).1.high.le)
  have h₂:(dock v p).left≤0:=le_of_tendsto (hV.tendsto.comp h.models) (Eventually.of_forall fun i=>(h.covers i).1.prior.le)
  exact ⟨⟨hs,h.live.zero,h.area.pos⟩,hf,h₁.lt_of_ne ((dock v p).unbroken p hf h.area).symm,h₂.lt_of_ne (shear_ne hf hs)⟩
end Peak
end Chambers.Skies.Median.Haven.Hazel