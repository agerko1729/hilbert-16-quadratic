import StrandBody261

/-! Analytic continuation of the outgoing
    saddle arc with bounded first variation on
    the whole half-line. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Strand
open Chambers.Affine

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {v:E} {z:ℝ→Plane} {K:E→Site}
structure Line (K:E→Site) (v:E) (z:ℝ→Plane) where
  δ:ℝ
  pos:0<δ
  g:E×ℝ→Plane
  solve:∀ᶠ w in 𝓝 v,∀ t<δ,Sound K g w t
  same:∀ t≤0,g (v,t)=z t
  converges:∀ᶠ w in 𝓝 v,Tendsto (fun t=>g (w,t)) atBot (𝓝 (K w).2)
  slope:Settles g v
  dips:Dips K v z g

omit [CompleteSpace E] in
theorem Body.common {k:Boot K v z} (b:Body k):
    ∀ᶠ w in 𝓝 v,∀t∈Icc k.a (k.a+1),b.g (w,t)=k.g (w,t):=by
  have hn:k.a+1<b.δ:=by linarith only [k.neg,b.pos]
  filter_upwards [k.solve,b.solve] with w hk hb
  have hm (g:E×ℝ→Plane) (t:ℝ) (h:Sound K g w t):
      HasDerivAt (fun s=>g (w,s)) ((field (K w).1).eval (g (w,t))) t:=by
    rw [field_eval];exact h.2
  exact FourCycles.Field.segment_unique (fun t ht=>hm _ _ (hb.2 _ ht.1 (ht.2.trans_lt hn)))
    (fun t ht=>hm _ _ (hk _ ht.2)) hb.1

omit [CompleteSpace E] in
theorem ToSaddle.line (h:ToSaddle K v z):Nonempty (Line K v z):=by
  obtain ⟨k⟩:=h.boot
  obtain ⟨b⟩:=k.body h
  let g (w:E×ℝ):=if w.2≤k.a then k.g w else b.g w
  have hi:∀ᶠ w in 𝓝 v,∀ t<k.a+1,g =ᶠ[𝓝 (w,t)] k.g:=by
    filter_upwards [eventually_eventually_nhds.mpr b.common] with w he t ht
    filter_upwards [prod_mem_nhds he (Iio_mem_nhds ht)] with x hx
    by_cases hh:x.2≤k.a
    · simp [g,hh]
    simpa [g,hh] using hx.1 _ ⟨le_of_not_ge hh,hx.2.le⟩
  refine ⟨⟨b.δ,b.pos,g,?_,?_,?_,?_,?_⟩⟩
  · filter_upwards [hi,k.solve,b.solve] with w hi hk hb t ht
    by_cases hh:t≤k.a
    · have hlt:t<k.a+1:=hh.trans_lt (lt_add_one _)
      exact (hk _ hlt.le).transfer (hi _ hlt)
    apply (hb.2 _ (le_of_not_ge hh) ht).transfer
    filter_upwards [continuousAt_snd.eventually_const_lt (lt_of_not_ge hh)] with x hx
    simp [g,hx.not_ge]
  · intro t ht
    by_cases hh:t≤k.a
    · simp only [g,ite_eq_left hh,k.same t ((hh.trans_lt (lt_add_one _)).le)]
    simp only [g,ite_eq_right hh,b.same t ⟨le_of_not_ge hh,ht⟩]
  · filter_upwards [k.converges] with w hw
    apply hw.congr'
    filter_upwards [eventually_le_atBot k.a] with t ht
    simp [g,ht]
  swap
  · intro hh
    have ht:Tendsto (Prod.snd:E×ℝ→ℝ) (𝓝 v ×ˢ atBot) atBot:=tendsto_snd
    filter_upwards [k.dips hh,ht.eventually (eventually_le_atBot k.a)] with w hw ht
    simpa [g,ht] using hw
  intro y
  obtain ⟨d,hd⟩:=k.slope y
  refine ⟨d,hd.congr' ?_⟩
  filter_upwards [eventually_lt_atBot (k.a+1)] with t ht
  rw [(hi.self_of_nhds t ht).fderiv_eq]
end Chambers.Strand
