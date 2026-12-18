import AscendDuetZero261
import AscendDuetOuter261

/-! At any limit from the left along the tilt path there is
    strict positive displacement at some smaller radius. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open Bautin (model)
open WideLast (tail tail_le)
variable {p : Params} {m : Plane} {t : ℝ} {b : FourCycles.Positive.Profile}

theorem move_lane (p : Params) (s t : ℝ) : fit (move p t) (path p s)=move p s := by
  rw [move_eq,move_eq]
  rfl

theorem Banks.arrival (h : Banks (move p t) b m) (hp : LargerSide p) (hr : 0<rise p)
    (he : t∈closure {s | s<t ∧ PairedAt (move p s)}) : Pulse (move p t) m := by
  obtain ⟨v,hv,hk⟩ := mem_closure_iff_seq_limit.mp he
  choose a ha using fun i => (hv i).2
  have hk' := hk.mono_left tail_le
  have hb : Tendsto (path p ∘ v) (tail:Filter ℕ) (𝓝 (base (move p t))) := by
    rw [move_eq]
    exact ((analytic p).continuous.tendsto t).comp hk'
  have hf (i) : Twin (fit (move p t) (path p (v i))) (a i) := by rw [move_lane];exact ha i
  obtain ⟨R,hR,hs,hu,hd⟩ := h.collar hb hf
  refine ⟨R,hs,hd,?_⟩
  by_contra! hn
  let d i := (ha i).choose_spec.2.2.some
  have hh := ((move_cont p).tendsto t).comp hk'
  have ht := track h.toWell hh (Eventually.of_forall fun i => (ha i).well)
  obtain ⟨x,hx,hx'⟩ := h.still.limit hh ht (Eventually.of_forall fun i => (d i).right)
  obtain ⟨g⟩ := guide hp h.zero h.upper h.positive
  have h₁ : x<R := hx'.elim (fun e=>e.1.symm ▸ hR) (hu x)
  have h₂ : ∀ᶠ z in 𝓝 (x,t),0<z.1 → z.2<t → g.Z z<g.Z (z.1,t) := by
    rcases hx' with ⟨rfl,ht⟩|hz
    · exact g.zero_rising h.toWell hr ht
    have hj : IsLocalMax (D (move p t) m) x := by
      filter_upwards [Ioo_mem_nhds hz.ray.pos h₁] with y hy
      exact (hn y hy).trans_eq (sub_eq_zero.mpr hz.fix).symm
    exact (vertical (g.reg hz) (g.push hp hr ⟨hz,hj.deriv_eq_zero⟩)).mono (fun _ h _ => h)
  obtain ⟨i,hi,hj,hk⟩ := (((hx.prodMk_nhds hk').eventually h₂).and
    ((hx.eventually (Iio_mem_nhds h₁)).and (hk'.eventually g.zeros))).exists
  have h₀ := (ha i).well.unique _ hk.2 hk.1
  have hy := hi (d i).right.ray.pos (hv i).1
  simp only [Guide.Z,g.anchor,h₀] at hy
  have hz : D (move p (v i)) (a i) (d i).hi=0 := sub_eq_zero.mpr (d i).right.fix
  rw [hz] at hy
  exact hy.not_ge (hn _ ⟨(d i).right.ray.pos,hj⟩)

theorem closure_left {a t : ℝ} {Q : ℝ → Prop} (ht : a<t) (h : ∀s∈Ico a t,Q s) :
    t∈closure {s | s<t ∧ Q s} := by
  apply closure_mono (show Ioo a t⊆{s | s<t ∧ Q s} from fun s hs=>⟨hs.2,h _ (Ioo_subset_Ico_self hs)⟩)
  rw [closure_Ioo ht.ne];exact ⟨ht.le,le_rfl⟩

theorem Reach.all (h : Reach p b) (hd : b.d<0) (s : FourCycles.Saddle.Flights p)
    (hv : PairedAt p) (hc : Carry p) (ht : t∈Ico 0 1) : PairedAt (move p t) := by
  have he := h.lift hd s hc
  let w := h.pitch hd
  have hr : 0<rise p := div_pos (mul_pos w.pole (add_pos zero_lt_one h.pos)) h.pos
  have hb (u : ℝ) (hu : u∈Icc 0 t) : ∃v a,Banks (move p u) v a ∧ (move p u).field.trace a<0 := by
    obtain ⟨v,a,hv⟩ := h.banks hd s ⟨hu.1,hu.2.trans ht.2.le⟩
    exact ⟨v,a,hv,hv.cool (w.alpha (hu.2.trans_lt ht.2))⟩
  refine forever (Q:=fun u=>PairedAt (move p u)) (a:=0) (b:=t) (by rw [move_zero];exact hv)
    ?_ ?_ t ⟨ht.1,le_rfl⟩
  · rintro u hu ⟨m,b,hm,hc,⟨v⟩⟩
    obtain ⟨g⟩ := guide h.toLargerSide hm.zero hm.upper hm.positive
    have hk := hm.valid hc v (he _ ⟨hu.1,hu.2.trans ht.2.le⟩)
    filter_upwards [g.site_tends.eventually (Affine.nest_lower hk m),g.zeros] with s hs hr ht
    obtain ⟨c,a,ha,hc'⟩ := hb s ht
    have hv := hs ((evalu _ _).symm.trans hr.1)
    change ((field (model (move p u))).nest m).encard≤((field (model (move p s))).nest (g.a s)).encard at hv
    rw [model_field,model_field,ha.unique _ hr.2 hr.1] at hv
    exact ⟨a,c,ha,hc',Fence.Port.pair ha.zero ha.upper ((v.count hc.ne).trans hv)⟩
  intro u hu hv
  obtain ⟨v,a,ha,hc⟩ := hb u (Ioc_subset_Icc_self hu)
  exact ⟨a,v,ha,hc,(ha.arrival h.toLargerSide hr (closure_left hu.1 hv)).pair ha.zero ha.upper hc⟩

end Chambers.Ascend.Duets
