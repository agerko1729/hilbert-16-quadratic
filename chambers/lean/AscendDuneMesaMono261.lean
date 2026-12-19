import AscendDuneMesaArc261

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


namespace Mesa
open Bautin.Sky (g off railA res)
open Bautin.Sky.Flight (run)
open Arch.Arc
variable {p:Params} (u:Flight p) {a b t s:ℝ}
local notation "N" => Bautin.Sky.slope
local notation "δ₀"=>Bautin.Sky.dip
variable {m : ℝ}
theorem rise_at (h:Sun p) (ha : 0<a) (hb : a<b) (hl : R u a<m) (hr : m<R u b) :
    ∃ y∈Ioo a b, 0≤F p m y := by
  by_contra! hn
  have he : 0<m-R u b := by
    apply FourCycles.Excursion.upcross (f:=fun t => m-R u t) hb
      (fun t ht => ((R_D u (ha.trans_le ht.1)).const_sub m).differentiableAt)
    · intro t ht hz
      have he := (sub_eq_zero.mp hz).symm
      have h₁ : a<t := lt_of_le_of_ne ht.1 (fun e => hl.ne (e.symm ▸ he))
      have h₂ : t<b := lt_of_le_of_ne ht.2 (fun e => hr.ne' (e ▸ he))
      have ht := ha.trans h₁
      have hd := hn t ⟨h₁,h₂⟩
      rw [←he,←speed u h ht] at hd
      rw [((R_D u ht).const_sub m).deriv]
      exact neg_pos.mpr (neg_of_mul_neg_right hd (u.run_pos ht).le)
    exact sub_nonneg.mpr hl.le
  exact hr.not_ge (sub_pos.mp he).le

theorem fall_at (h:Sun p) (ha : 0<a) (hb : a<b) (hl : m<R u a) (hr : R u b<m) :
    ∃ y∈Ioo a b, F p m y≤0 := by
  by_contra! hn
  have he : 0<R u b-m := by
    apply FourCycles.Excursion.upcross (f:=fun t => R u t-m) hb
      (fun t ht => ((R_D u (ha.trans_le ht.1)).sub_const m).differentiableAt)
    · intro t ht hz
      have he := sub_eq_zero.mp hz
      have h₁ : a<t := lt_of_le_of_ne ht.1 (fun e => hl.ne' (e.symm ▸ he))
      have h₂ : t<b := lt_of_le_of_ne ht.2 (fun e => hr.ne (e ▸ he))
      have ht := ha.trans h₁
      have hd := hn t ⟨h₁,h₂⟩
      rw [←he,←speed u h ht] at hd
      rw [((R_D u ht).sub_const m).deriv]
      exact pos_of_mul_pos_right hd (u.run_pos ht).le
    exact sub_nonneg.mpr hl.le
  exact hr.not_ge (sub_pos.mp he).le


theorem concave (h:Sun p) (hm:off p<m) (ha:0<a) (hab:a<b) (hbc:b<x)
    (hl:0≤F p m a) (hr:0≤F p m x):0<F p m b:=by
  have hb:=ha.trans hab
  have hc:=hb.trans hbc
  have he:(x-a)*F p m b-(x-b)*F p m a-(b-a)*F p m x=
      (x-a)*(x-b)*(b-a)*(δ₀ p*(1+2*p.q)*(m-off p)/(a*b*x)-p.C):=by
    unfold F;field_simp;ring
  have hp:=south h
  have hq:=h.bank
  have ht:=sub_pos.mpr hm
  have hh:=sub_pos.mpr (h.down.trans (show 0<δ₀ p*(1+2*p.q)*(m-off p)/(a*b*x) by positivity))
  have h₁:=sub_pos.mpr (hab.trans hbc)
  have h₂:=sub_pos.mpr hab
  have h₃:=sub_pos.mpr hbc
  apply pos_of_mul_pos_right (a:=x-a) _ h₁.le
  linarith only [he,mul_pos (mul_pos (mul_pos h₁ h₃) h₂) hh,mul_nonneg h₃.le hl,mul_nonneg h₂.le hr]
theorem low : Tendsto (R u) (𝓝[>] 0) (𝓝 (off p)):=by
  have hv:Tendsto (fun y:ℝ=>y) (𝓝[>] 0) (𝓝 0):=nhdsWithin_le_nhds
  unfold R
  simpa only [mul_zero,zero_add] using (u.tangent_low.mul hv).add_const (off p)
theorem higher (h:Range p) (M:ℝ):∀ᶠy in atTop,M<R u y:=by
  have hp:0<N u.b/2:=half_pos (north u h).1
  filter_upwards [u.end_high.eventually (Ioi_mem_nhds (half_lt_self (north u h).1)),eventually_gt_atTop (0:ℝ),
    eventually_gt_atTop (M/(N u.b/2))] with y hy ha he
  unfold R;linarith only [(div_lt_iff₀ hp).mp he,mul_lt_mul_of_pos_right hy ha,bench h]
theorem base (h:Range p) (hy:0<y):off p≤R u y:=le_add_of_nonneg_left (mul_nonneg (positive u h hy) hy.le)
theorem mono (h:Range p) (ha:0<a) (hab:a<b):R u a≤R u b:=by
  by_contra! hn
  obtain ⟨m,hm,hA⟩:=exists_between hn
  have hb:=ha.trans hab
  have h₀:=(base u h hb).trans_lt hm
  obtain ⟨l,hl,hlo⟩ := ((show ∀ᶠt in 𝓝[>] (0:ℝ), t∈Ioo 0 a from Ioo_mem_nhdsGT ha).and
    ((low u).eventually (gt_mem_nhds h₀))).exists
  obtain ⟨r,hr,hhi⟩ := ((eventually_gt_atTop b).and (higher u h m)).exists
  obtain ⟨x,hx,hx'⟩ := rise_at u h.toSun hl.1 hl.2 hlo hA
  obtain ⟨y,hy,hy'⟩ := fall_at u h.toSun ha hab hA hm
  obtain ⟨z,hz,hz'⟩ := rise_at u h.toSun hb hr hm hhi
  exact (concave h.toSun h₀ (hl.1.trans hx.1) (hx.2.trans hy.1) (hy.2.trans hz.1) hx' hz').not_ge hy'
theorem rate_nonneg (h:Range p) (ha : 0<a) : 0≤D u a := by
  by_contra! hn
  have hd : 0<deriv (fun t => R u a-R u t) a := by
    rw [((R_D u ha).const_sub _).deriv];exact neg_pos.mpr hn
  have hs := eventually_nhdsWithin_sign_eq_of_deriv_pos hd (sub_self _)
  obtain ⟨t,ht,hh⟩ := (eventually_mem_nhdsWithin.and
    (hs.filter_mono (show 𝓝[>] a≤𝓝 a from nhdsWithin_le_nhds))).exists
  exact (sub_pos.mp (sign_eq_one_iff.mp (hh.trans (sign_pos (sub_pos.mpr ht))))).not_ge (mono u h ha ht)

end Mesa

end Chambers.Ascend.Dune
