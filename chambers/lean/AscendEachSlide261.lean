import AscendEachOut261

/-! The free exterior sign propagates to the trace sheet. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open WideLast (tail tail_le)
variable {p : Params} {m : Plane} {b : FourCycles.Positive.Profile} {t : ℝ}

def Escapes (p : Params) := ∃m,Well p m ∧ Exits p m

theorem collar (h : Banks p b m) {ι : Type*} {l : Ultrafilter ι}
    {v : ι → Base} {a : ι → Plane} (hv : Tendsto v (l:Filter ι) (𝓝 (base p)))
    (hc : ∀i, Well (fit p (v i)) (a i) ∧ Exits (fit p (v i)) (a i)) :
    Outward p m ∧ (Limits p m).Nonempty := by
  have hh := (fit_cont p).continuousAt.tendsto.comp hv
  have ha := track h.toWell hh (Eventually.of_forall fun i => (hc i).1)
  have hw := hv.prodMk_nhds ha
  choose d hd₁ using fun i => (hc i).2.2
  obtain ⟨x,hx,hx'⟩ := h.still.limit hh ha (Eventually.of_forall fun i => hd₁ i)
  obtain ⟨R,hr,hs,hu,hd⟩ := h.still.collar ⟨x,hx'⟩
  refine ⟨⟨R,hr,hs,hu,lt_of_le_of_ne ?_ hd.symm⟩,_,hx'⟩
  have hb : ∀ᶠ n in (l:Filter ι),Span (fit p (v n)) (a n) (d n) R := by
    rcases hx' with ht|ht
    · filter_upwards [hw.eventually (hs.weak h.toWell ht.2)] with n hn
      exact (hn (hd₁ n).zero).part (hd₁ n).ray.pos
    have hy := ht.ray.pos
    filter_upwards [hw.eventually ((hs.part (half_pos hy)).near h.zero).2,
      hx.eventually (Ioi_mem_nhds (half_lt_self hy))] with n hn hu y hy
    exact hn y ⟨hu.le.trans hy.1,hy.2⟩
  have he := ((hs.part hr).near h.zero).1 R ⟨le_rfl,le_rfl⟩
  apply ge_of_tendsto (he.tendsto.comp hw)
  filter_upwards [hw.eventually (h.still.cut hr hu),hb] with n hn ht
  exact ((hc n).2.1.above (hd₁ n) hn ht).le


theorem arrival (h : Banks (move p t) b m)
    (he : t∈closure {s | s<t ∧ Escapes (move p s)}) : Outward (move p t) m ∧ (Limits (move p t) m).Nonempty := by
  obtain ⟨v,hv,hk⟩ := mem_closure_iff_seq_limit.mp he
  choose a ha using fun i => (hv i).2
  have hk' := hk.mono_left tail_le
  have hb : Tendsto (path p ∘ v) (tail:Filter ℕ) (𝓝 (base (move p t))) := by
    rw [move_eq]
    exact ((analytic p).continuous.tendsto t).comp hk'
  apply collar (a:=a) h hb
  intro i
  simp only [Function.comp_apply,move_lane]
  exact ha i

theorem out_all (h : Reach p b) (hd : b.d<0) (s : FourCycles.Saddle.Flights p)
    (hv : Escapes p) (ht : t∈Ico 0 1) : Escapes (move p t) := by
  let w := h.pitch hd
  have hb (u : ℝ) (hu : u∈Icc 0 t) : ∃v a,Banks (move p u) v a ∧ (move p u).field.trace a<0 := by
    obtain ⟨v,a,hv⟩ := h.banks hd s ⟨hu.1,hu.2.trans ht.2.le⟩
    exact ⟨v,a,hv,hv.cool (w.alpha (hu.2.trans_lt ht.2))⟩
  refine forever (Q:=fun u=>Escapes (move p u)) (a:=0) (b:=t) (by rw [move_zero];exact hv)
    ?_ ?_ t ⟨ht.1,le_rfl⟩
  · rintro u hu ⟨m,hm,ho,hk⟩
    obtain ⟨v,a,ha,hc⟩ := hb u hu
    have he := hm.unique _ ha.upper ha.zero
    subst a
    obtain ⟨g⟩ := guide h.toLargerSide hm.zero hm.upper hm.positive
    have hh : Tendsto (fun s=>(path p s,g.a s)) (𝓝 u) (𝓝 (base (move p u),m)) := by
      have hu : base (move p u)=path p u := by rw [move_eq];rfl
      simpa only [hu,g.anchor] using ((analytic p).continuous.continuousAt.prodMk g.smooth.continuousAt).tendsto
    filter_upwards [hh.eventually (ho.cold ha.still hc hk),g.zeros] with s hs hr ht
    obtain ⟨c,a,ha,hc'⟩ := hb s ht
    simp only [move_lane] at hs
    have hm := hs hr.1 hr.2
    rw [ha.unique _ hr.2 hr.1] at hm
    exact ⟨_,ha.toWell,hm⟩
  intro u hu hv
  obtain ⟨v,a,ha,hc⟩ := hb u (Ioc_subset_Icc_self hu)
  obtain ⟨ho,x,hh⟩ := arrival ha (closure_left hu.1 hv)
  exact ⟨_,ha.toWell,ho,x,hh.resolve_left (fun e=>hc.ne e.2)⟩

end Chambers.Ascend.Duets.OneEach