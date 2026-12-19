import SkiesMiddleWeak261

/-! Lifting a path through ordinary trace-zero points at
the nonextreme mark. The two extreme marks remain strong. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Chart Wheel Trine
def target (w : Data) : TraceWall.S := (w.f,w.q,w.r)
def Lifted (s : ℝ) (w : Data) := target w∈TraceWall.locus s 1
def Lane (s : ℝ) (w z : Data) := JoinedIn (TraceWall.locus s 1) (target w) (target z)
variable {w z : Data} {s t a:ℝ} (h : w.Roots)
include h
theorem weak_unique (ht : Turns w) : ∀x∈TraceWall.weak w.f,x=w.q := by
  intro x hx
  obtain ⟨_,hp,hr⟩ := exclusive h ht
  rcases h.marks hx.1 hx.2.1.le with rfl|hg|rfl
  · exact (hp.ne hx.2.2).elim
  · exact hg
  exact (hr.ne' hx.2.2).elim
theorem affine_good (ht : Turns w) (hf : tr w.f w.q≠0) : ¬badFinite w.f := by
  rintro ⟨x,hx,hd|⟨hd,he⟩⟩
  · exact h.regular_roots _ hx hd
  exact hf ((weak_unique h ht x ⟨hx,hd,he⟩) ▸ he)
theorem raised (ht : Turns w) (he : s≠0) (hc : 0≤s*tr w.f w.q)
    (hf : tr w.f w.q=0→ell w≠0) (hn : ¬neutral w.f) (hb : ¬circuit w.f) : Lifted s w := by
  have hu := weak_unique h ht
  have hv : TraceWall.Fair w.f := by
    apply TraceWall.fair h.regular_roots h.chart.infty.1 hn hb
    intro x hx
    obtain rfl := hu _ hx
    obtain ⟨u,hp,hh⟩ := first_mul h hx.2.2
    rw [hh];exact mul_ne_zero hp.ne' (hf hx.2.2)
  refine ⟨h.regular_roots,h.chart.infty.1,hv,⟨h.zn.2.1,hc,h.marked.2.1.2,he⟩,
    ⟨h.zn.2.2,?_,h.marked.2.2.2,one_ne_zero⟩,?_,fun x hx=>.inl (hu x hx)⟩
  · change 0≤1*tr w.f w.r
    rw [one_mul];exact (exclusive h ht).2.2.le
  exact fun e=>((neg_neg_of_pos h.hC).trans h.v).ne (congrArg Prod.fst e)

theorem lit_lift (hu : 0<test w) (hl : Lit w s) (he : s= -1 ∨ s=1 ∧ tr w.f w.s<0) : Lifted s w := by
  have hb := lit_safe h hu hl he
  have ht := hl.turns h
  have hn : s≠0 := by rcases he with rfl|⟨rfl,_⟩ <;> norm_num
  rcases hl with ⟨hz,hf⟩|⟨hz,_⟩
  · apply raised h ht hn (by rw [hz,mul_zero]) (fun _=>right_ne_zero_of_mul hf.ne) _ hb
    have hh : 0<ell w ∨ ell w<0 ∧ tr w.f w.s<0 := by
      rcases he with rfl|⟨rfl,hs⟩
      · exact .inl (by linarith only [hf])
      exact .inr ⟨by linarith only [hf],hs⟩
    exact Capture.nonneutral_of_hyperbolic (fun G hG=>(weak_vacant h hu hz hh G hG).elim)
  apply raised h ht hn hz.le (fun hh=>(right_ne_zero_of_mul hz.ne' hh).elim) _ hb
  apply Tests.Clean.no_neutral _ (wraps h ht)
  rcases he with rfl|⟨rfl,hs⟩
  · exact (expels h (by linarith only [hz]) hu.le).clean
  exact (contracts h hu.le (by linarith only [hz]) (.inl hs.le)).clean

omit h in
theorem Lane.joins (ha : Lane s w z) (hf : w.f∈U) (hg : z.f∈U) : JoinedIn U w.f z.f :=
  TraceWall.joins ha hf hg
omit h in
theorem arc {g : ℝ→Data} (hst : s≤t) (hm : ∀u∈Icc s t,Data.Smooth g u)
    (hr : ∀u∈Icc s t,(g u).Roots) (hv : ∀u∈Icc s t,Lifted a (g u)) :
    Lane a (g s) (g t) := by
  have hu : JoinedIn (Icc s t) s t :=
    ((convex_Icc s t : Convex ℝ (Icc s t)).isPathConnected ⟨s,le_rfl,hst⟩).joinedIn s ⟨le_rfl,hst⟩ t ⟨hst,le_rfl⟩
  have hc : ContinuousOn (fun u=>target (g u)) (Icc s t) := by
    intro u hx
    have hh := hm u hx
    have hk := hh.ct (hr u hx)
    have hq : ContinuousAt (fun t=>(g t).q) u := by
      simp only [Data.zenith];exact hh.C.neg.prodMk (continuousAt_const.div hh.C (hr u hx).hC.ne')
    exact (hk.fst.prodMk (hq.prodMk hk.snd.snd)).continuousWithinAt
  exact (hu.map hc).mono (by rintro _ ⟨u,hx,rfl⟩;exact hv u hx)
end Chambers.Skies.Median