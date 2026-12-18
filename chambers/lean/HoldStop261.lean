import HoldBest261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold.Stop
open Rich (m u w L cap pressure surplus R X D Box margin pole eigenRoot scale Z)
open Glide (K)
variable {f:Coeff} {P:Base} {r z:ℝ}
variable (h:Stop f P r)
include h
theorem alone (hs:Rich.surplus P r=0):P.a-1+m P r*r≠0 := by
  intro e
  have hu:u P r=(m P r)^2:=sub_eq_zero.mp hs
  have ha:P.a=1-r*m P r:=by linarith only [e]
  have hb:P.b=(m P r)^2+r*m P r:=by
    unfold u w at hu;rw [ha] at hu;unfold m at hu ⊢;linarith only [hu]
  have hk:K P=P.d*m P r:=by unfold K;rw [ha,hb];unfold m;ring
  have hh:meter P=0:=by
    unfold meter X R
    rw [hk,mul_div_cancel_left₀ _ h.time.ne',scale_mark h.root,hu,ha,hb]
    unfold m;ring
  exact h.tick.ne' hh
theorem high : 0<leadResultant P.W:=by
  have hx:leadResultant P.W=w P r*((P.a-1+m P r*r)^2+Rich.surplus P r*r^2) := by
    simp [leadResultant,Binary.resultant,Base.W,SecWeak.S,scale_mark h.root,Rich.surplus,u,m,w];ring
  rw [hx]
  apply mul_pos h.span
  rcases h.surplus.eq_or_lt with e|he
  · rw [←e,zero_mul,add_zero];exact sq_pos_of_ne_zero (h.alone e.symm)
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos he (sq_pos_of_ne_zero h.toShut.slope))
theorem lives {j:ℝ} (hj:R P j=0) : Rich.scale P j≠0:=by
  intro hz
  obtain ⟨t,ht⟩:=line_choice h.high
  have hp:=line_high ht (p:=(j,1)) (by simp)
  have hm:hom P.W (j,1) 0=0:=by
    unfold Rich.scale at hz
    unfold R at hj
    ext <;>simp [hom,Base.W,SecWeak.S]
    · linarith only [hz]
    linear_combination -hj-j*hz
  simp [hm,line] at hp
theorem lower (hz:z^2=1):0≤margin P r z:=
  h.edge.keep (fun t=>margin t.1 t.2 z) (Rich.cmargin h.height (h.lives (Rich.root_value h.height h.disc hz)))
    (fun _ hh=>(hh.safe hz).le)
theorem axis_pos : 0<L P r:=by
  refine lt_of_le_of_ne h.axis ?_
  intro e
  have hn:=h.lower (z:=1) (by norm_num)
  rw [margin,←e,zero_mul] at hn;linarith only [hn,sq_nonneg r]
theorem enough (hc:0<cap P r) (hz:z^2=1) : 0<margin P r z := by
  refine lt_of_le_of_ne (h.lower hz) ?_
  intro e
  have hj:=Rich.root_value h.height h.disc hz
  have hk:=h.lives hj
  let p:=pole P (eigenRoot P z)
  have hv:=Rich.normal h.root p
  change 0=L P r*Z r p-(1+r^2) at e
  rw [show vel P.W p=0 from Rich.pole_eq hk hj,show Z r 0=0 by simp [Z],←e,mul_zero,add_zero] at hv
  have hh: 1<Z r p := by
    apply lt_of_mul_lt_mul_left _ h.axis
    unfold cap at hc
    linarith only [e,hc]
  exact h.toShut.slope ((mul_eq_zero.mp ((mul_eq_zero.mp hv.symm).resolve_right (sub_pos.mpr hh).ne')).resolve_right
    (zero_lt_one.trans hh).ne')
theorem other (hc:0<cap P r) : ∀p,vel P.W p=0 → p.2≠0 → 1+r^2<L P r*Z r p :=
  Rich.all_poles h.height h.disc (h.enough hc (by norm_num)) (h.enough hc (by norm_num))
theorem cases : P.first=0 ∨ Rich.surplus P r=0 ∨ cap P r=0:=by
  rcases h.merit.lt_or_eq with he|he
  swap;exact .inl he
  rcases h.surplus.eq_or_lt with hs|hs
  · exact .inr (.inl hs.symm)
  rcases h.active.eq_or_lt with hc|hc
  · exact .inr (.inr hc.symm)
  exact (h.finish ⟨h.height,h.time,he,h.root,hs,h.span,h.axis_pos,hc,h.push,h.other hc,h.two⟩).elim
end Chambers.Sct.Hold.Stop