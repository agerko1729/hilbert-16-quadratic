import DuplexDomain261

/-! Contraction in the low-index region of the positive-degree
one-direction chart, with opposite signs at the two marks. -/
open Set
noncomputable section
namespace Chambers.Fence
open FourCycles (ReturnAt Surrounds)
open Chambers.Offset (Raw)
open Chambers.Tests (chart)
variable {p : Raw} {m : Plane}

def SimpleSide (p : Raw) := ∀ (w : (chart p).Roots) (b : FourCycles.Positive.Profile),
  FourCycles.Positive.Represents w.params b → 0<b.d → FourCycles.One.SourceDomain w.params b → False

theorem SimpleSide.low (hq : p.q ≤ 1/3) : SimpleSide p :=
  fun _ _ _ _ hd => hq.not_gt hd.q
theorem SimpleSide.front (ha : ∀ w : (chart p).Roots, w.params.R (-1)≤w.params.R w.params.A) :
    SimpleSide p := fun w _ hb _ hd => (ha w).not_gt (Two.asymmetric hb hd)
theorem Oval.pos_domain (h : Oval p) (hb : 0<p.B) (he : vel p.make m=0) (hy : 0<m.2)
    (hn : ∀ n, vel p.make n=0 → 0<n.2 → 0<tr p.make n) (hli : SimpleSide p) : Strict (field p.make) m := by
  have hx : 0<p.N := mul_pos (mul_pos hb (by linarith only [h.lo])) h.offset
  obtain ⟨w⟩ := Tests.roots hx
  have ho : 0 < w.change.scale := inv_pos.mpr (mul_pos hb w.hs)
  have ht : ContDiff ℝ 3 w.change.map := by
    change ContDiff ℝ 3 (fun z : Plane => w.matrix.apply z + 0)
    unfold FourCycles.Perko.Mat.apply;fun_prop
  have hv : w.params.saddleRange := w.params.saddleRange_of_positive (div_pos w.hr w.hs) h.lo h.hi
  have hq : 0 < w.params.k := sub_pos.mpr h.hi
  have hc : 1+4*w.params.k*w.params.C < 0 := by
    change 1+4*(1-p.q)*(p.C/p.B^2)<0
    rw [show 1+4*(1-p.q)*(p.C/p.B^2) = (p.B^2+4*(1-p.q)*p.C)/p.B^2 by field_simp]
    exact div_neg_of_neg_of_pos h.gap (sq_pos_of_pos hb)
  have hu (n : Plane) (he : w.params.field.eval n=0) (hy : 0<n.2) :
      0<w.params.field.trace n := by
    obtain ⟨z,rfl⟩ := w.change.map.surjective n
    have he' := w.change.symm.equilibrium he
    change (chart p).field.eval (w.change.map.symm (w.change.map z))=0 at he'
    rw [Homeomorph.symm_apply_apply,←Tests.spec,field_eval] at he'
    rw [w.ordinate] at hy
    have hl : 0<z.2 := by simpa using (lt_div_iff₀ w.hs).mp hy
    rw [Tests.Roots.scalar]
    apply mul_pos ho
    rw [←Tests.spec,field_trace]
    exact hn z he' hl
  rw [←field_eval,Tests.spec] at he
  rw [Tests.spec]
  apply Strict.pull w.change ho ht
  intro G hG P x hP
  have hs := (Tests.sides hv (w.change.equilibrium he) (Tests.Roots.mot w hy) hP.1 hG).1
  by_contra! hn'
  obtain ⟨b,hb,hd,hg⟩ := Two.necessary hv h.lo hq hc (Two.front hv h.lo hu) hs hP hn'
  exact hli w b hb hd hg

variable {n : Plane}
theorem Ends.narrow (h : Ends p m n) (hb : 0<p.B) (hm : 0<tr p.make m)
    (hli : SimpleSide p) : Strict (field p.make) m :=
  h.toOval.pos_domain hb h.top h.high
    (fun z hz hy => (h.upper z hy.le hz).symm ▸ hm) hli

open Chambers.Affine in
theorem unopp (h : Tests.Clean (field (opp p).make) (-n)) : Tests.Clean (field p.make) n := by
  apply Tests.Clean.unscale (by norm_num : (-1:ℝ)≠0)
  apply Tests.Clean.unpush (opp_frame p)
  rwa [show act (-Id2) n+0= -n by ext <;> simp [act,Id2]]

theorem Ends.clean_dual (h : Ends p m n) (hb : 0<p.B)
    (hm : 0<tr p.make m) (hn : tr p.make n<0)
    (h₁ : SimpleSide p) (h₂ : SimpleSide (Fence.opp p)) : p.make∈U := by
  have hq := (h.narrow hb hm h₁).clean
  have hp := unopp (h.opp.narrow hb (by simpa using neg_pos.mpr hn) h₂).clean
  apply h.regular hm.ne' hn.ne
  intro hx
  obtain ⟨G,P,x,hP,he⟩ := (Return.neutral_iff_return _).mp hx
  rcases h.surrounds hP.1 with hs|hs
  · exact hq _ hs _ _ hP he
  exact hp _ hs _ _ hP he

theorem Ends.low_dual (h : Ends p m n) (hb : 0<p.B)
    (hm : 0<tr p.make m) (hn : tr p.make n<0) (hl : p.q≤1/3) : p.make∈U :=
  h.clean_dual hb hm hn (SimpleSide.low hl) (SimpleSide.low hl)
end Chambers.Fence
