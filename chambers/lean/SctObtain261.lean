import SctSupport261

/-! A strong regular pair, a weak attractor with positive
    saddle trace, or any forced crossing at positive
    saddle trace gives a locally stable projection. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Base
open Wheel Chambers.Affine
variable {P : Base} {t : ℝ}

theorem cont_first : Continuous first := by unfold first a b h d SecWeak.ell;fun_prop

theorem Valid.supported (v : P.Valid) (hd : 0<P.d) (hf : P.first<0) : P.Supported := by
  have hs : Continuous (fun p : Base×ℝ => p.1.d) := by unfold d;fun_prop
  have hc : Continuous (fun p : Base×ℝ => p.1.first) := cont_first.comp continuous_fst
  refine ⟨v,?_⟩
  filter_upwards [v.aim,hs.continuousAt.eventually_const_lt hd,hc.continuousAt.eventually_lt_const hf]
    with p hp hd hf hv he
  have w := hp hv he
  exact ⟨w,w.lower hf hd.le⟩

theorem Valid.forced (v : P.Valid) (ht : t∈Ioo 0 (P.stop 0))
    (hs : 0<tr (P.F 0 t) (peg 1)) (hf : Tests.Forced (P.F 0 t) 0) : P.Supported := by
  have hh : Continuous (fun p : Base×ℝ => tr (p.1.F p.2 t) (peg 1)) :=
    (show Continuous (fun f => tr f (peg 1)) by unfold tr;fun_prop).comp (cont_trial t)
  refine ⟨v,?_⟩
  filter_upwards [v.aim,(cont_pair v).eventually_const_lt ht.2,hh.continuousAt.eventually_const_lt hs,
    ((cont_trial t).tendsto (P,0)).eventually hf] with p hp htop hpos hf hv he
  have w := hp hv he
  obtain ⟨K,hK,_⟩ := hf (p.1.origin _ _)
  obtain ⟨x,hx⟩ := w.path.crossing ⟨ht.1,htop⟩ hK
  exact ⟨w,w.above ⟨x,K,hx⟩ hpos⟩

theorem Valid.strong (v : P.Valid) (ht : t∈Ioo 0 (P.stop 0)) (hf : P.F 0 t∈U)
    (hc : (sizes (P.F 0 t) 0).2=2) : P.Supported ∧ P.Carries (P.F 0 t) := by
  have hm := (Capture.upper _ hf).mark hf (P.origin 0 t)
  have hh := (cont_trial t).tendsto (P,0)
  have he : ∀ᶠ p : Base×ℝ in 𝓝 (P,0), p.1.Valid → 0<p.2 → p.1.Keeps p.2 (P.F 0 t) := by
    filter_upwards [v.aim,(cont_pair v).eventually_const_lt ht.2,hh.eventually (Duet.Hyper.near_join hf),
      (hh.prodMk_nhds tendsto_const_nhds).eventually hm] with p hp htop hj hsize hv he
    have w := hp hv he
    have hcount : (sizes (p.1.F p.2 t) 0).2=2 := (congrArg Prod.snd (hsize (p.1.origin _ _))).trans hc
    have hok := Route.ok_of_count (L:=w.path) ⟨ht.1,htop⟩ hj.target_mem hcount
    exact ⟨w,(hok.chosen hj.target_mem).prepend hj⟩
  constructor
  · refine ⟨v,?_⟩
    filter_upwards [he] with p hh hv he
    obtain ⟨w,t,ht,_⟩ := hh hv he
    exact ⟨w,t,ht⟩
  have h₀ : Tendsto (fun e : ℝ => (P,e)) (𝓝[>] 0) (𝓝 (P,0)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  filter_upwards [h₀.eventually he,self_mem_nhdsWithin] with e hh he
  exact hh v he

end Chambers.Sct.Base
