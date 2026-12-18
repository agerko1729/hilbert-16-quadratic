/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberAscentBridge.lean from the manuscript archive.
   Only imports have been renamed. -/
import StrandRefCollision261
import StrandRefAscent261

/-!
The coefficient assumptions of the double-root comparison follow
from a single nonrepelling orbit about a strong upper sink. The
factorization of the nullcline yields the coefficient identity.
-/

open FourCycles FourCycles.Saddle ChamberLoopBarrier
noncomputable section
namespace ChamberAscentBridge
variable {q C θ α β m A u v : ℝ}

set_option maxHeartbeats 1500000 in
private theorem collision (w : ChamberCollision.Wall q C θ α β m A u v) :
    -b₁ q A α β θ*v+ChamberAscent.c₁ q A α β θ =
      β*dminus q A*delta q (-v)+α*dA q A*ChamberAscent.Kv q A v := by
  have hq := w.qpos
  have hk : 0 < 1-q := by linarith only [w.qlt]
  have hA := w.mpos.trans w.mlt
  have hm := w.mpos
  have hu := hA.trans w.Alt
  have hv := w.vpos
  have hh := sub_pos.mpr w.vlt
  let t := ChamberCollision.t q
  have ht : 0 < t := by unfold t ChamberCollision.t; positivity
  let X := q*A^2*t^2/v^2
  let Y := X*(2/v-(1-1/A)/(q*t))
  have hx : X=C*m*u := by
    unfold X
    apply (div_eq_iff (pow_ne_zero _ hv.ne')).mpr
    linarith only [w.constant]
  have hy : Y=C*(m+u) := by
    have hrec : 2/v-(1-1/A)/(q*t)=1/m+1/u := by
      have H : 2*q*t/v = 1-1/A+q*t*(1/m+1/u) := w.reciprocal
      field_simp at H ⊢
      linarith only [H]
    rw [show Y=X*(2/v-(1-1/A)/(q*t)) from rfl,hrec,hx]
    field_simp; ring
  have ha : α=(A+v)^2*(A*Y-X-C*A^2)/(A^2*(1+A)) := by
    rw [hy,hx]
    have H := w.atA
    field_simp at H ⊢
    linarith only [H]
  have hb : β=(1-v)^2*(C+Y+X)/(1+A) := by
    rw [hy,hx]
    apply (eq_div_iff (by positivity)).mpr
    linarith only [w.atNeg]
  have hθ : θ=C+q*(1+q)*t^2/(1-q) := by
    field_simp
    linarith only [w.adjust]
  unfold b₁ ChamberAscent.c₁ delta dminus dA ChamberAscent.Kv
  rw [ha,hb,hθ,show 1+ -v = 1-v by ring]
  unfold Y X t ChamberCollision.t
  field_simp
  ring

theorem of_return {p : Params} (hp : p.indefinite) {z : Plane}
    (heq : p.field.eval z=0) (hsink : p.field.trace z<0) (hy : 0 < z.2)
    {Γ : Orbit} {P : ℝ → ℝ} {r : ℝ} (hsur : Surrounds Γ z)
    (hr : ReturnAt p.field Γ P r) (hn : deriv P r ≤ 1)
    {v : ℝ} (hv : 0 < v) (hr₀ : p.R (-v)=0) (hr₁ : deriv p.R (-v)=0) :
    ChamberAscent.Wall p.q p.A p.α p.β p.θ v := by
  have hm : p.field.attractingFocus z := by
    obtain ⟨y,hy',hmv,⟨T,hT,hper⟩,hg⟩ := hr.periodic
    let L : Loop p.field := ⟨y,hy',hmv,T,hT,hper⟩
    exact ⟨enclosed_good (L:=L) (hg.symm ▸ hsur) heq,hsink⟩
  have hΓ := ChamberCollision.sink_cycle (Confinement.horiz p) hm hsur hr.periodic
  obtain ⟨u,l,w,_,_⟩ := ChamberCollision.of_return hp hm hy hΓ hr hn hv hr₀ hr₁
  have ha := (ChamberHigh.indefinite_sink hp hm hy hΓ hr hn).1
  have hβ := ha.2.1.2.2.2.trans ha.2.2.2.1
  have hA := hp.1
  have hq := w.qpos
  have hk : 0 < 1-p.q := sub_pos.mpr hp.2.2.2
  refine ⟨hq,w.qlt,?_,ha.2.2.1,hβ,?_,w.vlt,?_,?_,collision w⟩
  · have h := ha.2.2.2.2.1
    unfold Params.pStar Params.p Params.k at h
    field_simp at h
    linarith only [h]
  · have he : ChamberAscent.fval p.q p.A = p.f p.p := by
      unfold ChamberAscent.fval Params.f Params.p Params.k
      field_simp
      ring
    rw [he,mul_comm]
    exact ((lt_div_iff₀ hβ).mp ha.2.2.2.2.2).le
  · have h := ChamberCollision.single_collision hp heq hsink hy hsur hr hn hv hr₀ hr₁
    unfold Params.t at h
    field_simp at h
    linarith only [h]
  · have hu := hA.trans w.Alt
    have ht : 0 < ChamberCollision.t p.q := by unfold ChamberCollision.t; positivity
    have H : 1-1/p.A < 2*p.q*ChamberCollision.t p.q/v := by
      rw [w.reciprocal]
      exact lt_add_of_pos_right _ (by positivity)
    unfold ChamberCollision.t at H
    field_simp at H
    linarith only [H]

#print axioms of_return
end ChamberAscentBridge
