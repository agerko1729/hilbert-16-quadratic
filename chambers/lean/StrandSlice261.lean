import StrandLine261

/-! Analytic parameter-dependent intersection
    of a saddle arc with a transverse vertical section. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Strand
open Chambers.Affine

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {v:E} {z:ℝ→Plane} {K:E→Site}
structure Slice (K:E→Site) (v:E) (z:ℝ→Plane) extends Line K v z where
  time:E→ℝ
  base:time v=0
  reg:AnalyticAt ℝ time v
  hit:∀ᶠ w in 𝓝 v,(g (w,time w)).1=(z 0).1
  unique:∀ᶠ p in 𝓝 (v,0),(g p).1=(z 0).1 ↔ time p.1=p.2
theorem ToSaddle.slice (h:ToSaddle K v z) (hu:(vel (K v).1 (z 0)).1≠0):Nonempty (Slice K v z):=by
  obtain ⟨L⟩:=h.line
  have hh:=L.solve.self_of_nhds 0 L.pos
  let H(p:E×ℝ):=(L.g p).1
  have hv:H (v,0)=(z 0).1:=congrArg Prod.fst (L.same _ le_rfl)
  have hc:ContDiffAt ℝ ω H (v,0):=hh.1.contDiffAt.fst
  have hn:(ω:WithTop ℕ∞)≠0:=by simp
  have hi:(fderiv ℝ H (v,0) ∘L .inr ℝ E ℝ).IsInvertible:=by
    have he:HasDerivAt (fun s:ℝ=>H (v,s)) (vel (K v).1 (z 0)).1 0:=by
      rw [←L.same 0 le_rfl];exact hh.2.fst
    have hd:HasDerivAt (fun s:ℝ=>(v,s)) (0,1) 0:=(hasDerivAt_const (0:ℝ) v).prodMk (hasDerivAt_id' (0:ℝ))
    have ht:=((hc.differentiableAt hn).hasFDerivAt.comp_hasDerivAt _ hd).unique he
    have hh:fderiv ℝ H (v,0) (0,1)≠0:=ht.trans_ne hu
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hh),?_⟩
    ext;simp
  refine ⟨⟨L,hc.implicitFunction hn hi,hc.implicitFunction_apply_self hn hi,
    (hc.contDiffAt_implicitFunction hn hi).analyticAt,?_,?_⟩⟩
  · exact (hc.eventually_apply_implicitFunction hn hi).mono fun _ h=>h.trans hv
  rw [←hv]
  exact hc.eventually_apply_eq_iff_implicitFunction hn hi
def Slice.height (s:Slice K v z) (x:E):=(s.g (x,s.time x)).2
omit [CompleteSpace E] in
theorem Slice.analytic (s:Slice K v z):AnalyticAt ℝ s.height v:=by
  have ha:ContDiffAt ℝ ω s.g (v,s.time v):=by rw [s.base];exact (s.solve.self_of_nhds _ s.pos).1.contDiffAt
  exact ((ha.comp (f:=fun w=>(w,s.time w)) v (contDiffAt_id.prodMk s.reg.contDiffAt)).snd).analyticAt
omit [CompleteSpace E] in
theorem Slice.zero (s:Slice K v z):s.height v=(z 0).2:=by rw [height,s.base,s.same _ le_rfl]
end Chambers.Strand
