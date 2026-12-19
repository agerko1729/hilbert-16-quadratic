import AscendDuneArchPast261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}

open FourCycles Confinement
open Bautin.Sky.Flight (past)
open Chambers.Angle (spin)
variable {w:Space} {z:ℝ→Space} {u:Flight p}

theorem never (h:Well p m) (hz:Trajectory (model p) z) (hw:0<(z t).2):affine (z t)≠m:=by
  intro he
  exact hz.affine_moving hw.ne' (by rw [he,←evalu,h.zero])

theorem last (h : Well p m) (hz : Trajectory (model p) z)
    (hp : past z⊆u.inside) (hf:p.field.trace m^2<4*p.field.det m) :
    ∃ t, t<0 ∧ m.1<(affine (z t)).1 ∧ (affine (z t)).2=m.2 := by
  have hw := past_pos hz hp
  obtain ⟨a,b,hab,hb,ha,hh⟩ := roll h hz hp hf
  let y := fun t => m.2-(affine (z t)).2
  have hy (t : ℝ) : HasDerivAt y (-((z t).2*(vel (model p) (affine (z t))).2)) t := by
    have hv : HasDerivAt (fun t => (affine (z t)).2) ((z t).2*(vel (model p) (affine (z t))).2) t :=
      (hz.affine_rate (hw t).ne').snd
    exact hv.const_sub m.2
  by_contra! hn
  have hc := Excursion.upcross hab (fun t _ => (hy t).differentiableAt) (by
    intro t ht ht'
    have hneg := ht.2.trans_lt hb
    have heq := (sub_eq_zero.mp ht').symm
    have hx : (affine (z t)).1<m.1 := by
      apply lt_of_le_of_ne
      · exact le_of_not_gt (fun hh => hn t hneg hh heq)
      intro h₁
      exact never h hz (hw t) (Prod.ext h₁ heq)
    rw [(hy t).deriv,←evalu,←launch_at heq,h.launch_rate]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (hw t) (mul_neg_of_neg_of_pos (sub_neg.mpr hx) h.upper)))
    (sub_nonneg.mpr ha.le)
  exact (sub_neg.mpr hh).not_ge hc.le

theorem last_hit (h : Well p m) (hz : Trajectory (model p) z)
    (hp : past z⊆u.inside) (hf:p.field.trace m^2<4*p.field.det m)
    (hx : 0<x) (h₀ : affine (z 0)=launch m x) :
    ∃ t y, t<0 ∧ 0<y ∧ affine (z t)=launch m y ∧
      p.field.FirstHit (markRay m) (launch m y) (launch m x) := by
  have hw := past_pos hz hp
  obtain ⟨a,ha,ha₁,ha₂⟩ := last h hz hp hf
  obtain ⟨b,hb,hb'⟩ := h.before hz (hw _) hx h₀
  have hc : Continuous (affine ∘ z) := continuous_iff_continuousAt.mpr fun t =>
    (hz.affine_rate (hw t).ne').continuousAt
  let S := Icc a b ∩ {t | m.1≤(affine (z t)).1 ∧ (affine (z t)).2=m.2}
  have hk : IsCompact S := isCompact_Icc.inter_right
    ((isClosed_le continuous_const hc.fst).inter (isClosed_eq hc.snd continuous_const))
  have hi : a∈S := ⟨⟨le_rfl,le_of_not_gt (fun e => (hb' _ ⟨e,ha⟩).ne ha₂)⟩,ha₁.le,ha₂⟩
  obtain ⟨t,ht,hm⟩ := hk.exists_isMaxOn ⟨_,hi⟩ continuous_id.continuousOn
  have hneg := ht.1.2.trans_lt hb
  have hpos := lt_of_le_of_ne ht.2.1 (fun e => never h hz (hw t) (Prod.ext e.symm ht.2.2))
  have h₁ := (launch_at ht.2.2).symm
  have hh : ∀ s∈Ioo t 0, affine (z s)∉markRay m := by
    rintro s hs ⟨r,hr,hv⟩
    have hy : (affine (z s)).2=m.2 := by rw [←hv];simp [launch]
    have hs' : s≤b := le_of_not_gt (fun e => (hb' _ ⟨e,hs.2⟩).ne hy)
    have hc : m.1≤(affine (z s)).1 := by rw [←hv];exact le_add_of_nonneg_right hr.le
    exact hs.1.not_ge (hm ⟨⟨ht.1.1.trans hs.1.le,hs'⟩,hc,hy⟩)
  have hr := clock_hit hz hw hneg hh
  rw [h₁,h₀,model_field] at hr
  exact ⟨t,_,hneg,sub_pos.mpr hpos,h₁,hr⟩


theorem floor_test (h:Well p m) (hf:(Limit.fixed (model p)).Finite) (ht':p.field.trace m^2<4*p.field.det m)
    {r:ℝ}(hr:r∈Ioo 0 (h.edge u)):∃y∈Ico r (h.edge u),rayReturn p.field.reverse m y≤y:=by
  obtain ⟨z,hz,hz₀,hp⟩ := h.travel u hf hr
  obtain ⟨y,v,hy,hv,heq,hm⟩ := past_max hz hp hz₀
  have hy₀:=hr.1.trans_le hy
  have hy' : y<h.edge u := (h.sector_at u y).mp (heq ▸ (hp hv).2)
  obtain ⟨w,hw,hw₀,hw'⟩ := travel_past hz.solution hv
  have hv' : compact (model p) (w 0)≠0 := by
    rw [hw₀]
    intro he
    have ha := congrArg Prod.snd (finite_zero (hp hv).1.ne' he).2
    rw [heq,←evalu,h.launch_rate] at ha
    exact (mul_pos hy₀ h.upper).ne' ha
  have ht := hw.trajectory hv'
  have hplace : affine (w 0)=launch m y := by rw [hw₀,heq]
  have hwS := hw'.trans hp
  obtain ⟨t,s,hs,hs₀,ht',hhit⟩ := last_hit h ht hwS ht' hy₀ hplace
  have hsmall := hm s (w t) (hw' (subset_closure ⟨t,hs.le,rfl⟩)) ht'

  exact ⟨y,⟨hy,hy'⟩,((h.back_hit hy₀ hs₀ hhit).2).trans_le hsmall⟩

theorem reverse_span (h:Well p m) (hf:(Limit.fixed (model p)).Finite) (ht:p.field.trace m^2<4*p.field.det m)
    {r:ℝ}(hr:r∈Ioo 0 (h.edge u)):HasRay p.field.reverse m r:=by
  obtain ⟨z,hz,he,hp⟩:=h.travel u hf hr
  obtain ⟨_,_,_,hs,_,hv⟩:=last_hit h hz hp ht hr.1 he
  exact (h.back_hit hr.1 hs hv).1

theorem fallback (h:Well p m) (hf:(Limit.fixed (model p)).Finite) (ht:p.field.trace m^2<4*p.field.det m)
    (hr:x<h.edge u) (hx:HasRay p.field m x) (hd:Δ p m x<0):∃y,Cross p m y:=by
  let a:=rayReturn p.field m x
  have ha:a<x:=sub_neg.mp hd
  obtain ⟨y,hy,he⟩:=floor_test h hf ht ⟨hx.pos,hr⟩
  have hs {t:ℝ} (ht':t∈Icc a y):HasRay p.field.reverse m t:=reverse_span h hf ht
    ⟨hx.reverse.1.pos.trans_le ht'.1,ht'.2.trans_lt hy.2⟩
  have hu:0≤Confinement.delta p.field.reverse m a:=sub_nonneg.mpr (ha.le.trans_eq hx.reverse.2.symm)
  obtain ⟨s,hs',hh⟩:=intermediate_value_Icc' (f:=Confinement.delta p.field.reverse m)
    (ha.le.trans hy.1)
    (fun t ht=>(((hs ht).regular h.back_zero).1.sub analyticAt_id).continuousAt.continuousWithinAt)
    ⟨sub_nonpos.mpr he,hu⟩
  exact ⟨s,h.forward_fixed (hs hs') (sub_eq_zero.mp hh)⟩
end Arch

end Chambers.Ascend.Dune
