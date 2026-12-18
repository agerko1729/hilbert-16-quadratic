import CrowdGeneric261
import CrowdOrdered261

/-! Characterization when the source is on the lone
side of the rectangular chart. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Offset (Raw)
variable {p : Raw} {m s : Plane}

theorem below_form (ho : Oval p) (hs : SimpleZeros p.make) (hf : Full p.make) (hg : p.g=1)
    (hm : vel p.make m=0) (hy : m.2<0) (hz : vel p.make s=0) (hd : det p.make s<0) (hu : 0<s.2) :
    ∃ w,Roots w ∧ w.chart p.B=p ∧ m=w.b := by
  have he := hf s m
  push Not at he
  obtain ⟨z,hz',hs',hm'⟩ := he
  rcases lt_or_gt_of_ne ((rectangular _).point hz' ho.offset.ne').1 with hx|hx
  · obtain ⟨w,h,he⟩ := upper_pack ho hs hg hz hu hm hy hz' hs' hx
    exact ⟨w,h,he,h.lower (t:=p.B) (by rwa [Binest.Data.F,he]) hy.le⟩
  obtain ⟨w,h,he⟩ := upper_pack ho.opp (simple_opp hs) hg
    (m:= -m) (n:= -s) (z:= -z) (by rwa [opp_vel]) (neg_pos.mpr hy)
    (by rwa [opp_vel]) (neg_neg_of_pos hu) (by rwa [opp_vel]) (neg_injective.ne hm') (neg_neg_of_pos hx)
  have hun : -s=w.b := h.lower (t:=(opp p).B) (by rwa [Binest.Data.F,he,opp_vel]) (neg_nonpos.mpr hu.le)
  have ht := (h.signs (opp p).B).2.1
  rw [Binest.Data.F,he,←hun,opp_det] at ht
  exact (ht.not_gt hd).elim

theorem bottom_off (ho : Oval p) (hs : SimpleZeros p.make) (hf : Full p.make) (hb : p.B≠0)
    (hm : Tests.At p.make m) (hy : m.2<0) (ht : 0<tr p.make m)
    (hz : vel p.make s=0) (hd : det p.make s<0) (hu : 0<s.2) : False := by
  obtain ⟨M,hM,k,he⟩ := unit_frame ho
  have ht' := ht.trans_eq (k.eigenvalues m).1.symm
  have hm' := hm.push k
  have hh := unit_oval ho
  obtain ⟨w,h,ha,hu⟩ := below_form hh (Wheel.simple_push k hs) (hf.push k) rfl hm'.zero
    (by rw [he];exact div_neg_of_neg_of_pos hy ho.offset)
    (s:=act M s+0) (by rw [k.forward,hz,act_zero]) ((k.eigenvalues s).2.trans_lt hd)
    (by rw [he];exact div_pos hu ho.offset)
  let t := (unit p).B
  have hn : t≠0 := mul_ne_zero hb ho.offset.ne'
  change w.chart t=unit p at ha
  rw [←ha,hu] at ht' hm'
  rw [←ha] at hh
  exact h.unmarked hh hn ht' (carries_iff.mpr
    (hm'.showUp.resolve_left (fun he=>ht'.ne' ((field_trace _ _).symm.trans he))))

theorem Model.no_flat (h : Model p) (hm : vel p.make m=0) (hy : 0<m.2)
    (hz : vel p.make s=0) (hd : det p.make s<0) (hu : s.2<0) : p.g≠0 := by
  intro he
  have eq (v : Plane) (hv : vel p.make v=0) (hh : v.2≠0) : v.1=0 ∧ p.C*v.2^2+p.e*v.2+p.j=0 := by
    have h₁ : v.1=0 := (mul_eq_zero.mp (by simpa [Raw.make,he] using (rectangular p).xy hv)).resolve_right hh
    have h₂ := congrArg Prod.fst hv
    simp [vel,hom,Raw.make,h₁] at h₂
    exact ⟨h₁,by linarith only [h₂]⟩
  obtain ⟨a,ha'⟩ := eq m hm hy.ne'
  obtain ⟨b,hb'⟩ := eq s hz hu.ne
  have hx : p.C*(m.2+s.2)+p.e=0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (sub_pos.mpr (hu.trans hy)).ne'
    linarith only [ha',hb']
  have ha : 0<p.e+2*p.C*s.2 := by linarith only [hx,mul_pos_of_neg_of_neg h.cp (sub_neg.mpr (hu.trans hy))]
  simp [Raw.make,det,b] at hd
  linarith only [hd,mul_neg_of_pos_of_neg ha hu]

theorem Model.forward (h : Model p) (hs : SimpleZeros p.make) (hf : Full p.make) (hb : p.B≠0)
    (hm : Tests.At p.make m) (hy : 0<m.2) (ht : 0<tr p.make m)
    (hz : vel p.make s=0) (hd : det p.make s<0) (hu : s.2<0) : 0<p.g := by
  rcases lt_or_gt_of_ne (h.no_flat hm.zero hy hz hd hu) with he|he
  swap;exact he
  have k := Tests.map_down p
  have ho : Oval (Tests.down p) := ⟨h.lo,h.hi,h.mirror.gap,neg_pos.mpr he⟩
  exact (bottom_off ho (Wheel.simple_push k hs) (hf.push k) (neg_ne_zero.mpr hb)
    hm.lower (neg_neg_of_pos hy) (by rwa [Tests.down_trace])
    (s:=Tests.Y s) (by rw [←Tests.my_formula,k.forward,hz,act_zero]) (by rwa [Tests.down_det]) (neg_pos.mpr hu)).elim
end Chambers.Fence.Crowd
