import DuplexObstacle261

/-! Noncontracting returns prohibit hidden saddle-node
collisions between the damping roots in a strong limit. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Two
open FourCycles (Params)
variable {p : Params} {m n : Plane} {u : ℕ → Params}

theorem Bay.ascend (h : Bay p) : Ascend.OneSide p := ⟨h.A,h.q,h.lt,h.gap⟩
theorem Bay.marked (h : Bay p) (hr : 0<p.R p.A) (hz : p.field.eval m=0) (hy : p.A≤m.2) :
    0<p.field.det m ∧ 0<p.field.trace m ∧ ChamberFlightGap.Clear true p m := by
  have hh := h.ascend
  obtain ⟨_,he,hf,hd,ht⟩ := Ascend.zero_form hh hz
  have hm := hy.lt_of_ne (fun e => hr.ne' (e.symm ▸ hf))
  have hn := hh.positive hm hf hr.le
  have hv := h.A.trans hm
  refine ⟨hd.symm ▸ mul_pos_of_neg_of_neg (neg_neg_of_pos hv) hn,?_,?_⟩
  · rw [ht,Params.h]; exact div_pos (mul_pos (sub_pos.mpr hm) (add_pos zero_lt_one hv)) hv
  intro z _ ho hg
  change p.A≤z.2 at ho
  obtain ⟨_,he',hf',_⟩ := Ascend.zero_form hh hg
  have hm' := ho.lt_of_ne (fun e => hr.ne' (e.symm ▸ hf'))
  have hu := hh.unique ho hf' (hh.positive hm' hf' hr.le).le hy hf hn.le
  exact Prod.ext (by rw [he',he,hu]) hu

theorem mark_limit (h : Bay p) (hr : 0<p.R p.A) (hh : ∀ i,Hub (u i)) (v : ∀ i, Neutral (u i))
    (hc : ChamberPeriodicLimit.converges (fun i => (u i).field) p.field)
    (hm : Tendsto (fun i => (v i).m) atTop (𝓝 m)) (hz : p.field.eval m=0) (ha : p.A≤m.2) : Hub p := by
  obtain ⟨hd,ht,hz'⟩ := h.marked hr hz ha
  have hk : ChamberFlightConvergence.Returns u (fun i => (v i).m) (fun i => (v i).G)
      true (fun i => (v i).R) (fun i => (v i).x) :=
    ⟨fun i => (v i).zero,fun i => (v i).holds,fun i => (v i).on_top (hh i).toBay,
      fun i => (v i).back,Eventually.of_forall (fun i => (v i).slope.ge)⟩
  rcases ChamberFlightConvergence.sequence hk hc hm ⟨h.A,h.q,h.lt⟩ hd (Ascend.gap h.ascend) hz' with
    he|⟨_,_,_,_,L,_,J,_⟩
  · exact (ht.ne' he.1).elim
  obtain ⟨Q,x,hQ⟩ := J.returns
  have hs := (J.physical hQ).2
  obtain ⟨b,hb,hd,hb'⟩ := necessary h.range h.q h.k h.gap hr J.upper hQ hs
  have H := Ascend.Box.of_domain hb hd hb'
  refine ⟨h,fun y hy he => ?_⟩
  rcases lt_or_gt_of_ne he with he|he
  · exact H.opposite ⟨hy.1,he⟩
  rcases hy.2.eq_or_lt with rfl|hk
  · exact hr
  exact H.projection J.upper hQ hs hz ha J.enclosed ⟨he,hk⟩

theorem extract_mark {F : ℕ → Coeff} {f : Coeff} {a : ℕ → Plane} (hv : Tendsto F atTop (𝓝 f))
    (hf : LeadingRegular f) (he : ∀ n, vel (F n) (a n)=0) :
    ∃ m : Plane, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (a ∘ φ) atTop (𝓝 m) := by
  obtain ⟨R,_,hR⟩ := Zeros.uniform_bound hf
  have hb : ∀ᶠ n in atTop, a n∈Metric.closedBall 0 R := by
    filter_upwards [hv.eventually hR] with n hn
    exact hn (he n)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hb
  let k (n : ℕ) := n+N
  have hk : StrictMono k := fun i j hij => Nat.add_lt_add_right hij N
  have hs (n : ℕ) : (a ∘ k) n∈Metric.closedBall 0 R := hN (k n) (Nat.le_add_left _ _)
  obtain ⟨x,_,φ,hφ,hl⟩ := (isCompact_closedBall (0:Plane) R).tendsto_subseq hs
  exact ⟨x,k ∘ φ,hk.comp hφ,hl⟩

theorem limit_hub (h : Bay p) (hr : 0<p.R p.A) (hh : ∀ i,Hub (u i)) (v : ∀ i, Neutral (u i))
    (hc : ChamberPeriodicLimit.converges (fun i => (u i).field) p.field)
    (hF : Tendsto (fun i => model (u i)) atTop (𝓝 (model p)))
    (hA : Tendsto (fun i => (u i).A) atTop (𝓝 p.A)) : Hub p := by
  have he (i) : vel (model (u i)) (v i).m=0 := (Ascend.evalu _ _).symm.trans (v i).zero
  obtain ⟨m,φ,hφ,hm⟩ := extract_mark hF (leading_of_good_infinity h.oval.infinity) he
  have hv : Continuous (fun z : Coeff × Plane => vel z.1 z.2) := by unfold vel hom;fun_prop
  have hp : vel (model p) m=0 := tendsto_nhds_unique
    (hv.continuousAt.tendsto.comp ((hF.comp hφ.tendsto_atTop).prodMk_nhds hm))
    (tendsto_const_nhds.congr' (Eventually.of_forall (fun n => (he (φ n)).symm)))
  have hn (i) : (u i).A≤(v i).m.2 :=
    ((hh i).slope (v i).high (Tests.data (hh i).toBay.range (v i).zero (v i).high).1).1.le
  have ha := le_of_tendsto_of_tendsto (hA.comp hφ.tendsto_atTop) hm.snd_nhds (Eventually.of_forall (fun n => hn (φ n)))
  exact mark_limit h hr (fun n => hh (φ n)) (fun n => v (φ n)) (hc.comp hφ.tendsto_atTop) hm
    ((Ascend.evalu _ _).trans hp) ha
end Chambers.Fence.Two
