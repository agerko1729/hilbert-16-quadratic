import SkiesHazelCloud261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Hazel
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)
open Larch (Bank Proper Sap Grove)

variable {m:Plane} {I J L R:ℝ}
open FourCycles FourCycles.One.Stable
open FourCycles.Confinement (disk_return horiz)
open Vale (Core Under)

variable {b:ℝ}

open Sycamore (Twin Plot Banked Pass)
variable {g:ℝ→Params} {t s:ℝ} {n:ℝ→Plane}

variable {r u:ℝ}

variable {d:ℝ}

open Holly (Span Vessel Band Touch)
open Ash.March (matchAt)

theorem capA (h:Mark p) (hq:0<p.q) (he:grade p=0):p.A≤1/p.q:=by
  rw [h.grade,Ascend.score] at he
  have hh:=mul_pos (mul_pos h.k_pos (sq_pos_of_pos (add_pos zero_lt_one h.toArea.pos))) h.theta
  have hr:=neg_of_mul_neg_left (show (p.q*p.A-p.k)*p.β<0 by linarith only [he,hh]) (h.theta.trans h.toArea.back).le
  unfold Params.k at hr
  apply (le_div_iff₀ hq).mpr;linarith only [hr,hq]
def dome (v:Deck) (f:Coeff) (b:ℝ):Set (Patch×ℝ):={z|Cloud v f b (form z.1) z.2}
theorem compact (h:Holly.Ticket v f b p m y):IsCompact (closure (dome v f b)):=by
  let H:=1/v.q
  let K:= -(v.C/v.B^2)+(1+v.q)*p.t^2
  let S:=Icc (v.C/v.B^2) 0 ×ˢ Icc (2:ℝ) H ×ˢ Icc (-H/(4*v.q)) (K*H) ×ˢ Icc (0:ℝ) 1
  let F:=fun z:Data=>(((v.q,z.1),z.2.1,z.2.2.1,Ascend.ceiling (form ((v.q,z.1),base p)) z.2.1 z.2.2.1),z.2.2.2)
  have hc:Continuous F:=by unfold F Ascend.ceiling Basin.form Params.t;dsimp;fun_prop
  have hs:IsCompact (F '' S):=(isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).image hc
  apply hs.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hs.isClosed
  rintro ⟨z,t⟩ ⟨ht,hm,he,hq,hC⟩
  let g:=form z
  have hl:Span g:=ht.span
  have hd:Quay g:=⟨hl.pos,hl.q,hl.sun.right,hl.C,hm.pole,hl.back,hl.opens⟩
  change g.q=v.q at hq
  change (v.C/v.B^2)≤g.C at hC
  have ha:g.A≤H:=by unfold H;rw [←hq];exact capA hm hl.q he
  obtain ⟨h₁,h₂⟩:=bounds_e (p:=g) hm hd
  have hq':=v.tilt
  have hp:g.t=p.t:=by unfold Params.t;rw [hq,h.go.1]
  have hn: |g.C+(1+g.q)*g.t^2|≤K:=by
    rw [hq,hp];unfold K
    have he:=mul_nonneg (add_pos zero_lt_one hq').le (sq_nonneg p.t)
    apply abs_le.mpr;constructor <;> linarith only [hl.C,hC,he]
  refine ⟨(g.C,g.A,g.e,t),⟨⟨hC,hl.C.le⟩,⟨hl.large.le,ha⟩,⟨?_,h₂.trans (mul_le_mul hn ha hl.pos.le ((abs_nonneg _).trans hn))⟩,
    Ioo_subset_Icc_self ht.paid.1⟩,?_⟩
  · rw [hq] at h₁
    exact (div_le_div_of_nonneg_right (neg_le_neg ha) (by positivity)).trans h₁.le
  unfold F
  rw [←hq]
  exact Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl hm.ceiling))) rfl
end Chambers.Skies.Median.Haven.Hazel