import SkiesAshWell261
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

namespace March
variable {a:ℝ}

def At (v:Deck) (z:Patch):=Proper (matchAt v z) (form z)
theorem starts (h:Bank p) (hf:Proper v p):At v (code p):=by
  unfold At;rw [match_eq (z:=code p) h.toRest.toSun hf.1];exact hf
theorem order_ct (v:Deck) (h:Sun p) (y:ℝ):ContinuousAt (fun z=>Larch.order (matchAt v z) (form z) y) (code p):=by
  have hn:1+2*(code p).1.1≠0:=h.bank.ne'
  obtain ⟨hk,hq,_,_⟩:=flow (z:=code p) v h
  unfold Larch.order Params.t Deck.B Basin.form;fun_prop (disch:=exact hn)
theorem fixed_ct (h:Sun p) (y:ℝ):ContinuousAt (fun z:Patch=>well (form z) y) (code p):=
  (well_ct (y:=y) h).comp (f:=fun z:Patch=>(z,y)) (continuousAt_id.prodMk continuousAt_const)
theorem holds_near (h:Bank p) (hv:At v (code p)):
    ∀ᶠ z in 𝓝 (code p),Bank (form z)→At v z:=by
  obtain ⟨y,hy,hz⟩:=hv.2.1.opens
  have hu:=inner h hy hz.le
  have he:=Larch.ordering h hv hu hz
  have hc:=h.toRest.toSun
  filter_upwards [(order_ct v hc y).eventually_const_lt he,(fixed_ct hc y).eventually_lt_const hz,
    (flow (z:=code p) v hc).L_cont.eventually_const_lt hv.2.2.1] with z hh hz ht hg
  exact ⟨ok v hg.toRest.toSun,hg.quay ⟨y,hy,hz⟩,ht,Larch.ranked hg hu hz hh.le⟩
theorem edge (h:Bank p) (he:p.θ=0∨Bright p) (ho:side p false)
    (hv:code p∈closure {z|Bank (form z)∧At v z}):At v (code p):=by
  let w:=matchAt v (code p)
  have hc:=h.toRest.toSun
  have hw:w.fit p:=ok (z:=code p) v hc
  have hn:w.L p≠0:=by
    rcases he with a|a
    · exact intact w p hw h a
    exact Birch.intact w p hw (h.cool a.1 a.2)
  have ha:0<w.L p:=by
    by_contra! hl
    have hg:∀ᶠ z in 𝓝 (code p),(matchAt v z).L (form z)<0:=(flow (z:=code p) v hc).L_cont.eventually_lt_const (lt_of_le_of_ne hl hn)
    obtain ⟨u,hu,hh⟩:=(mem_closure_iff_frequently.mp hv).and_eventually hg |>.exists
    exact hh.not_ge hu.2.2.2.1.le
  refine ⟨hw,h.quay ho,ha,?_⟩
  obtain ⟨y,hy,hz⟩:=ho
  have hu:=inner h hy hz.le
  apply Larch.ranked h hu hz
  by_contra! hl
  have hg:∀ᶠz in 𝓝 (code p),Larch.order (matchAt v z) (form z) y<0∧well (form z) y<0:=
    ((order_ct v hc y).eventually_lt_const hl).and ((fixed_ct hc y).eventually_lt_const hz)
  obtain ⟨z,hv,hh,he⟩:=(mem_closure_iff_frequently.mp hv).and_eventually hg |>.exists
  exact hh.not_ge (Larch.ordering hv.1 hv.2 hu he).le
theorem holds (h:Clear v p) (ha:a∈Icc p.A (top p)):At v (code (walk p a)):=by
  refine Duets.forever (Q:=fun t=>At v (code (walk p t))) (by rw [back h];exact starts h.tree h.act) ?_ ?_ a ha
  · intro t ht hh
    filter_upwards [(walk_ct h.tree ht.1).eventually (holds_near (tree h ht) hh)] with u hu hg
    exact hu (tree h hg)
  intro t ht hh
  have hk:=Ioc_subset_Icc_self ht
  refine edge (tree h hk) ?_ (opens h hk) ?_
  · rcases ht.2.eq_or_lt with rfl|he
    · exact .inl ((ignite ..).trans (finish h.tree))
    exact .inr (bright h ⟨ht.1.le,he⟩)
  apply mem_closure_of_tendsto ((walk_ct h.tree ht.1.le).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio t)))
  filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
  exact ⟨tree h ⟨hs.1.le,hs.2.le.trans ht.2⟩,hh s (Ioo_subset_Ico_self hs)⟩
end March
end Chambers.Skies.Median.Haven.Ash