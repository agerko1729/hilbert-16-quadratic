import AscendDuetFrame261

/-! Normalization of the more populous nest including time orientation. -/
open Set
noncomputable section
namespace Chambers.Ascend.Duets
open Chambers.Affine
open Bautin (model)
open Offset (Raw)
open FourCycles (Params)
variable {x : U} {m : Plane} {p : Raw} {f : Coeff} {n : ℕ∞ × ℕ∞}

theorem second (h : sizes f m=n) (hv : n.1≠n.2) : ∃b,occupied f b ∧ m≠b := by
  by_contra! hn
  have he : (field f).cycles=(field f).nest m := by
    apply Subset.antisymm _ (fun _ hg => hg.1)
    intro G hG
    obtain ⟨b,hb,hz⟩ := (FourCycles.disk_marks _).cover hG
    rwa [hn b hb]
  exact hv (h ▸ congrArg Set.encard he)

structure Data (n : ℕ∞ × ℕ∞) (p : Params) (m : Plane) : Prop extends LargerSide p where
  high : 0<m.2
  size : sizes (model p) m=n
  live : model p∈U
  mark : m∈p.field.marks
  back : ∃b∈p.flipped.field.marks,0<b.2

theorem data {p : Params} (hp : LargerSide p) (hy : 0<m.2) (hu : model p∈U)
    (hn : sizes (model p) m=n) (hk : n.2≠0) (hv : n.1≠n.2) : Data n p m := by
  have ho : occupied (model p) m := occupied_iff.mpr (by rw [hn];exact hk)
  obtain ⟨b,hb,he⟩ := second hn hv
  have ht := opposite ho hb he
  have hr : Chart.Rect (model p) := by simp [Chart.Rect,model]
  simp [jac,model] at ht
  have hf : b.2<0 := neg_of_mul_neg_right ht hy.le
  change m∈(field (model p)).marks at ho
  change b∈(field (model p)).marks at hb
  rw [model_field] at ho hb
  exact ⟨hp,hy,hn,hu,ho,p.flipPoint b,(p.flipConjugacy hp.pos.ne').mark hb,div_pos (neg_pos.mpr hf) hp.pos⟩

def Via (x : U) (p : Params) (a : Plane) :=
  (0<p.field.trace a ∧ JoinedIn U x.val (reflect (model p))) ∨
  (p.field.trace a<0 ∧ JoinedIn U x.val (-(model p)))

theorem normalized (hv : n.1≠n.2) (hn : n.2≠0) (hq : 0<p.q) (hk : p.q<1)
    (hg : 0<p.B^2+4*(1-p.q)*p.C) (hs : (Tests.chart p).score<0)
    (hz : Source n p.make m) (hy : 0<m.2) (hj : JoinedIn U x.val (reflect p.make)) :
    ∃z a,Data n z a ∧ Via x z a := by
  have hm : occupied p.make m := occupied_iff.mpr (by rw [hz.size];exact hn)
  obtain ⟨b,hb,he⟩ := second hz.size hv
  have hr : Chart.Rect p.make := by simp [Chart.Rect,Raw.make]
  have hN : 0<p.N := by
    simpa [Binest.raw,Raw.make] using (Binest.N_pos ⟨m,b,hm,hb,he⟩ hz.reg hr)
  obtain ⟨w⟩ := Tests.roots hN
  have hp : LargerSide w.params := by
    refine ⟨div_pos w.hr w.hs,hq,hk,?_,score_strict w hq hk hs⟩
    change 0<1+4*(1-p.q)*(p.C/p.B^2)
    have hB : p.B≠0 := w.B_ne
    rw [show 1+4*(1-p.q)*(p.C/p.B^2)=(p.B^2+4*(1-p.q)*p.C)/p.B^2 by field_simp]
    exact div_pos hg (sq_pos_of_ne_zero hB)
  have ht := hz.warm
  rw [←field_trace,Tests.spec] at ht
  have h := (sizes_scale w.change.nz p.make m).trans ((push_model w).sizes_eq m)
  rw [mat,hz.size] at h
  rcases lt_or_gt_of_ne w.change.nz with hl|hl
  · have hu := hj.trans (reversed_model w hl hz.reg)
    refine ⟨w.params,w.change.map m,data hp (Tests.Roots.mot w hy) ((neg_U _).mp hu.target_mem) h.symm hn hv,
      .inr ⟨?_,hu⟩⟩
    rw [Tests.Roots.scalar];exact mul_neg_of_neg_of_pos hl ht
  have hu := directed_model w hl hz.reg
  refine ⟨w.params,w.change.map m,data hp (Tests.Roots.mot w hy) hu.target_mem h.symm hn hv,
    .inl ⟨?_,hj.trans (reflected_path _ hu)⟩⟩
  rw [Tests.Roots.scalar];exact mul_pos hl ht

theorem frame (h : Low n x.val m) (hn : n.1≠n.2) (hw : n.2≠0)
    (hl : leadingTag x.val=2) (ht : angularTag x.val=3) : ∃p a,Data n p a ∧ Via x p a := by
  obtain ⟨p,b,hz,hy,hj,hq,hk,hg,hs⟩ := upper h hl ht
  obtain ⟨c,hg,ht,hv,hu⟩ := larger_c hz hq hk hg hs
  exact normalized (p:=varyC p b c) hn hw hq hk hg ht hv hy (hj.trans (reflected_path _ hu))

end Chambers.Ascend.Duets
