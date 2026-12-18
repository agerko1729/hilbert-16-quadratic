import StrandDips261

/-! Restrict the unstable motion to any
    analytic parameter family of saddles. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Strand
open Chambers.Affine

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {v:E} {z:ℝ→Plane} {K:E→Site}
structure ToSaddle (K:E→Site) (v:E) (z:ℝ→Plane) : Prop where
  analytic:AnalyticAt ℝ K v
  solve:∀ᶠ w in 𝓝 v,vel (K w).1 (K w).2=0
  good:Good (mat (K v))
  ode:∀ t, HasDerivAt z (vel (K v).1 (z t)) t
  limit:Tendsto z atBot (𝓝 (K v).2)
def Sound (K:E→Site) (g:E×ℝ→Plane) (w:E) (t:ℝ):=
  AnalyticAt ℝ g (w,t) ∧ HasDerivAt (fun s=>g (w,s)) (vel (K w).1 (g (w,t))) t
omit [CompleteSpace E] in
theorem Sound.transfer {f g:E×ℝ→Plane} {t:ℝ} (h:Sound K f v t) (he:g =ᶠ[𝓝 (v,t)] f):Sound K g v t:=by
  have hh:ContinuousAt (fun s:ℝ=>(v,s)) t:=by fun_prop
  have hp:=h.2.congr_of_eventuallyEq (hh.eventually he)
  rw [←he.self_of_nhds] at hp
  exact ⟨h.1.congr he.symm,hp⟩
def Settles (g:E×ℝ→Plane) (v:E):=∀ x:E,∃ d:Plane,Tendsto (fun t=>fderiv ℝ g (v,t) (x,0)) atBot (𝓝 d)
def Dips (K:E→Site) (v:E) (z:ℝ→Plane) (g:E×ℝ→Plane):=
    (∀ᶠ t in atBot,(vel (K v).1 (z t)).2<0) →
      ∀ᶠ w in 𝓝 v ×ˢ atBot,(vel (K w.1).1 (g w)).2<0
structure Boot (K:E→Site) (v:E) (z:ℝ→Plane) where
  a:ℝ
  neg:a< -2
  g:E×ℝ→Plane
  solve:∀ᶠ w in 𝓝 v,∀ t≤a+1,Sound K g w t
  same:∀ t≤a+1,g (v,t)=z t
  converges:∀ᶠ w in 𝓝 v,Tendsto (fun t=>g (w,t)) atBot (𝓝 (K w).2)
  slope:Settles g v
  dips:Dips K v z g
def pair (K:E→Site) (u:E×ℝ):Trace:=(K u.1,u.2)
omit [CompleteSpace E] in
theorem analytic_pair (h:AnalyticAt ℝ K v) (t:ℝ):AnalyticAt ℝ (pair K) (v,t):=
  (h.comp (x:=(v,t)) analyticAt_fst).prod analyticAt_snd
omit [CompleteSpace E] in
theorem settled (h:AnalyticAt ℝ K v) (T:Thread (K v)) (x:ℝ):Settles (T.play x ∘ pair K) v:=by
  intro y
  let p:=fderiv ℝ K v y
  refine ⟨_,(T.variation x p).congr' ?_⟩
  have hm:Tendsto (fun t:ℝ=>(K v,t)) atBot (𝓝 (K v) ×ˢ atBot):=tendsto_const_nhds.prodMk tendsto_id
  filter_upwards [hm.eventually (T.flight x)] with t ht
  have hd:=h.differentiableAt.hasFDerivAt
  have he:HasFDerivAt (pair K)
      ((fderiv ℝ K v ∘L .fst ℝ E ℝ).prod (.snd ℝ E ℝ)) (v,t):=
    (hd.comp (v,t) hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have hh:=ht.1.differentiableAt.hasFDerivAt.comp (v,t) he
  rw [hh.fderiv];rfl
omit [CompleteSpace E] in
theorem ToSaddle.boot (h:ToSaddle K v z):Nonempty (Boot K v z):=by
  obtain ⟨T⟩:=thread h.good
  obtain ⟨x,hx⟩:=T.exact_tail h.solve.self_of_nhds h.limit (.of_forall h.ode)
  let g:=T.play x ∘ pair K
  obtain ⟨P,hP,Q,hQ,hr⟩:=eventually_prod_iff.mp (T.flight x)
  obtain ⟨b,hb⟩:=eventually_atBot.mp (hQ.and hx)
  let a:=min b (-1)-2
  have ha:a+1≤b:=by unfold a;linarith [min_le_left b (-1)]
  have hn:a< -2:=by unfold a;linarith [min_le_right b (-1)]
  refine ⟨⟨a,hn,g,?_,fun _ ht=>(hb _ (ht.trans ha)).2.symm,?_,settled h.analytic T x,?_⟩⟩
  · filter_upwards [h.analytic.continuousAt.eventually hP,h.analytic.eventually_analyticAt,h.solve] with w hp hs he t ht
    obtain ⟨hf,ho⟩:=hr hp (hb _ (ht.trans ha)).1
    exact ⟨hf.comp (f:=pair K) (x:=(w,t)) (analytic_pair hs t),ho he⟩
  swap
  · intro hd
    have ht:Tendsto (pair K) (𝓝 v ×ˢ atBot) (𝓝 (K v) ×ˢ atBot):=
      (h.analytic.continuousAt.tendsto.comp tendsto_fst).prodMk tendsto_snd
    have hs:Tendsto (Prod.fst:E×ℝ→E) (𝓝 v ×ˢ atBot) (𝓝 v):=tendsto_fst
    filter_upwards [ht.eventually (T.descending x h.solve.self_of_nhds hx hd),hs.eventually h.solve] with w hw he
    exact hw he
  have hh:ContinuousAt (fun w:E=>(K w,(0:ℝ))) v:=h.analytic.continuousAt.prodMk continuousAt_const
  filter_upwards [hh.eventually T.analytic.eventually_analyticAt,
    h.analytic.continuousAt.eventually (mat_smooth.continuous.continuousAt.eventually h.good.near)] with w hw hz
  have hs:=hw.continuousAt.tendsto.comp (Thread.run_at x hz)
  rw [T.start] at hs
  exact hs
end Chambers.Strand
