import StrandEdgeInside261

/-! Side barrier above the weak focus. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Fade
open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
open ChamberWeakWall (Wall)
variable {p:Params} {z:Space}
namespace Edge
variable {d u r l N B T Y q C A:ℝ}
namespace Stock
variable (h:Stock p B d u r N T Y) {y:ℝ}
include h
theorem weight:200<M N d:=by
  rw [M,lt_div_iff₀ h.rules.pos]
  linarith only [h.rules.big,h.rules.next,h.rules.above,h.rules.short]
theorem side {w:Plane} (hl:p.A≤w.2) (hu:w.2≤16*N*T)
    (hx:|w.1|=M N d*B*T):0<(p.field.eval w).1:=by
  have ht:=h.Tp
  have hn:=h.np
  have hb:=h.factor
  have hm:0<M N d:=zero_lt_one.trans h.rules.heavy
  have hp:0<1-p.A+w.2:=by linarith only [hl]
  have hd:M N d*d=1000*N:=by rw [M,div_mul_cancel₀ _ h.rules.pos.ne']
  let U:=N*B^2*T^2
  have hU:0<U:=by unfold U;positivity
  have h₁:1000*U*M N d≤p.q*w.1^2:=by
    have ha:=mul_le_mul_of_nonneg_right h.index.1 (sq_nonneg w.1)
    have he:d*w.1^2=1000*U*M N d:=by
      rw [←sq_abs,hx]
      unfold U
      linear_combination (M N d*B^2*T^2)*hd
    exact he ▸ ha
  have h₂: -16*U*M N d≤(1-p.A+w.2)*w.1:=by
    have he:1-p.A+w.2≤16*N*B*T:=by
      have hi:=le_mul_of_one_le_left (mul_pos hn ht).le h.Bbig.le
      linarith only [hi,hu,h.big]
    have ha:=mul_le_mul_of_nonneg_right he (abs_nonneg w.1)
    have hh:=mul_le_mul_of_nonneg_left (neg_abs_le w.1) hp.le
    rw [hx] at ha hh
    unfold U;linarith only [ha,hh]
  have h₃: -128*U≤p.e*w.2:=by
    rw [h.size];unfold U
    linarith only [mul_le_mul_of_nonneg_left hu (show 0≤B^2*T by positivity)]
  have h₄:0<p.j:=by have hh:=h.rules.pos;have ha:=h.ap;have hv:=h.tp;exact lt_trans (by positivity) h.stock.1
  rw [Params.field_eval];dsimp only
  linarith only [h₁,h₂,h₃,h₄,hU,le_mul_of_one_le_right hU.le h.rules.heavy.le,mul_nonneg h.pos.le (sq_nonneg w.2)]
theorem unit (hy:p.A≤y):|2*D p/y|≤1:=by
  have hz:=h.ap.trans_le hy
  have hd:=h.Dpos
  rw [abs_of_nonneg (by positivity),div_le_one hz]
  exact h.high.trans hy

end Stock
open Wire
variable {m:Plane} {j b t:ℝ}
theorem sign_abs (s:Rail v m j b):|j|=1:=by nlinarith only [sq_abs j,abs_nonneg j,s.sign]

namespace Stock
variable (h:Stock (decode v) B d u r N T Y) (hw:Well (decode v)) (hc:Crest v m) (s:Rail v m j b)
include h hw hc s
theorem bound (ht:t≤0) (hy:(decode v).A≤s.y t):-j*speed (decode v) (s.z t)≤2*M N d*B*T:=by
  let S:=M N d*B*T
  have hS:1<S:=one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le h.rules.heavy h.Bbig.le) h.rules.long.le
  have hh (u:ℝ):-j*u≤|u|:=by simpa only [abs_mul,abs_neg,sign_abs s,one_mul] using le_abs_self (-j*u)
  have hm:|m.1|≤1:=by
    have he:m.1= -(2*D (decode v)/m.2):=by
      rw [show m.1=(decode v).xNull m.2 from congrArg Prod.fst (hc.form hw),Params.xNull_eq,D];ring
    rw [he,abs_neg];exact h.unit s.top.le
  let P(x:ℝ):= -j*(s.z x).1
  have hl:Tendsto P atBot (𝓝 (-j*m.1)):=tendsto_const_nhds.mul s.limit.fst_nhds
  obtain ⟨a,ha,ha'⟩:=((eventually_lt_atBot t).and (hl.eventually_lt_const ((hh _).trans_lt (hm.trans_lt hS)))).exists
  have ho (x:ℝ) (hx:x∈Icc a t):HasDerivAt P (-((decode v).field.eval (s.z x)).1) x:=by
    have he:HasDerivAt (fun x:ℝ=>(s.z x).1) (j*((decode v).field.eval (s.z x)).1) x:=(velocity s (hx.2.trans ht)).fst
    refine (he.const_mul (-j)).congr_deriv ?_
    linear_combination -((decode v).field.eval (s.z x)).1*s.sign
  have hr (x:ℝ) (hx:x∈Icc a t) (he:P x=S):-((decode v).field.eval (s.z x)).1<0:=by
    have hz:=hx.2.trans ht
    apply neg_neg_of_pos
    apply h.side (hy.trans (s.anti.antitoneOn hz ht hx.2)) ((s.distance hz).le.trans (h.cap (hc.pos hw) (hc.root hw)))
    have hb:=congrArg abs he
    simpa only [P,abs_mul,abs_neg,sign_abs s,one_mul,abs_of_pos (zero_lt_one.trans hS)] using hb
  have he:=Barriers.fence ho ha'.le hr t ⟨ha,le_rfl⟩
  have hb: -j*(2*D (decode v)/(s.z t).2)≤1:=(hh _).trans (h.unit hy)
  unfold P S at he
  unfold S at hS
  unfold speed
  linarith only [he,hb,hS]
end Stock
end Edge
end Chambers.Sct.Jump.Fade
