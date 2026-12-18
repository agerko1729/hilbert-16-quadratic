import DuplexRise261
import DuplexTube261

/-! A common roof over the four free parameters. -/
open Set
noncomputable section
namespace Chambers.Fence.Two
open FourCycles (Params)
open Chambers.Fence.Fact.Shape (mix mix_pos)
variable {p v : Params} {t : ℝ}

def slack (p : Params) := -1/(4*p.k)-p.C
theorem Bay.positive (hp : Bay p) : 0<slack p :=
  sub_pos.mpr ((lt_div_iff₀ (show 0<4*p.k by linarith only [hp.k])).mpr (by linarith only [hp.gap]))
def base (p v : Params) (t : ℝ) : Params :=
  let q := mix p.q v.q t
  ⟨q,-1/(4*(1-q))-mix (slack p) (slack v) t,mix p.A v.A t,mix p.e v.e t,mix p.j v.j t⟩
theorem Bay.base (h : Bay p) (k : Bay v) (ht : t∈Icc 0 1) : Bay (Two.base p v t) := by
  have ha : 0<(Two.base p v t).k := sub_pos.mpr (mix_bound h.lt k.lt ht)
  refine ⟨mix_pos h.q k.q ht,ha,mix_pos h.A k.A ht,?_⟩
  have hb : (Two.base p v t).C < -1/(4*(Two.base p v t).k) :=
    sub_lt_self _ (mix_pos h.positive k.positive ht)
  linarith only [(lt_div_iff₀ (show 0<4*(Two.base p v t).k by linarith only [ha])).mp hb]
theorem base_zero (p v : Params) : base p v 0=p := by simp [base,mix,slack,Params.k]
theorem base_one (p v : Params) : base p v 1=v := by simp [base,mix,slack,Params.k]
def top (p : Params) := rise p (max p.j (roof p))
theorem Bay.top (h : Bay p) : OpenBay (Two.top p) := h.ready (le_max_right _ _)
theorem OpenBay.join_top (h : OpenBay p) : JoinedIn U (model p) (model (top p)) :=
  h.up (le_max_left _ _)

variable {f : ℝ → Params}
structure Motion (f : ℝ → Params) (t : ℝ) : Prop where
  q : ContinuousAt (fun x => (f x).q) t
  C : ContinuousAt (fun x => (f x).C) t
  A : ContinuousAt (fun x => (f x).A) t
  e : ContinuousAt (fun x => (f x).e) t
  j : ContinuousAt (fun x => (f x).j) t

theorem Bay.motion (h : Bay p) (k : Bay v) (ht : t∈Icc 0 1) : Motion (Two.base p v) t := by
  have ha : 0<1-mix p.q v.q t := (h.base k ht).k
  have hh (a b : ℝ) : ContinuousAt (mix a b) t := by unfold mix;fun_prop
  refine ⟨hh _ _,?_,hh _ _,hh _ _,hh _ _⟩
  change ContinuousAt (fun s => -1/(4*(1-mix p.q v.q s))-mix (slack p) (slack v) s) t
  exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_const.sub (hh _ _))) (show 4*(1-mix p.q v.q t)≠0 by positivity)).sub (hh _ _)

theorem Motion.flip (h : Motion f t) (k : Bay (f t)) : Motion (fun x => (f x).flipped) t :=
  ⟨h.q,h.C,continuousAt_const.div h.A k.A.ne',h.e.neg.div h.A k.A.ne',h.j.div (h.A.pow 2) (pow_ne_zero _ k.A.ne')⟩

theorem Motion.bound (h : Motion f t) (k : Bay (f t)) : ContinuousAt (fun x => boundary (f x)) t := by
  have ha := k.A
  have hq := k.q
  obtain ⟨u,v,w,r,s⟩ := h
  have hh (g : ℝ → ℝ) (hc : ContinuousAt g t) (hn : g t≠0) :
      ContinuousAt (fun x => (f x).R (g x)) t := by
    unfold Params.R Params.xNull
    fun_prop (disch:=positivity)
  have h₁ := hh (fun _ => -1) continuousAt_const (by norm_num)
  have h₂ := hh (fun x => (f x).A) w ha.ne'
  unfold boundary reserve limit cap diff Params.t
  fun_prop (disch:=positivity)

theorem Motion.main (h : Motion f t) (k : Bay (f t)) : ContinuousAt (fun x => model (top (f x))) t := by
  have hz : ContinuousAt (fun x => max (f x).j (roof (f x))) t :=
    h.j.max ((h.bound k).max (((h.flip k).bound k.flip).mul (h.A.pow 2)))
  have hq := k.q
  obtain ⟨u,v,w,r,s⟩ := h
  dsimp only [model,top,rise,asRaw,Offset.Raw.make]
  fun_prop (disch:=positivity)

theorem OpenBay.link (h : OpenBay p) (k : OpenBay v) : JoinedIn U (model p) (model v) := by
  have hp := h.toHub.toBay
  have hv := k.toHub.toBay
  have hg : ContinuousOn (fun t => model (top (base p v t))) (Icc 0 1) :=
    fun _ ht => ((hp.motion hv ht).main (hp.base hv ht)).continuousWithinAt
  have hu : JoinedIn U (model (top p)) (model (top v)) := by
    apply JoinedIn.ofLine hg (by rw [base_zero]) (by rw [base_one])
    rintro _ ⟨t,ht,rfl⟩;exact (hp.base hv ht).top.regular
  exact (h.join_top.trans hu).trans k.join_top.symm
end Chambers.Fence.Two
