import CrowdBoth261

/-! Extract the full two-occupied chart from the actual
component, including its orientation. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Offset (Raw)
open Binest (Twins)
variable {p : Raw} {m n : Plane} {f g : Coeff}

theorem Full.push {M : Matrix2} {v : Plane} (h : Full f) (a : Pushes M v f g) : Full g := by
  intro m n he
  let u := a.conjugacy
  apply h (u.map.symm m) (u.map.symm n)
  intro z hz
  have hv := u.equilibrium ((field_eval _ _).trans hz)
  rcases he _ ((field_eval _ _).symm.trans hv) with e|e
  · exact .inl (by rw [←e,Homeomorph.symm_apply_apply])
  exact .inr (by rw [←e,Homeomorph.symm_apply_apply])

theorem from_saddle (h : Twins f) (hv : (Zeros.saddles f).ncard≠0) : Full f := by
  obtain ⟨a,b,ha,hb,hn⟩ := h
  have hh : (Zeros.saddles f).Nonempty := by
    by_contra! he;rw [he,ncard_empty] at hv;exact hv rfl
  obtain ⟨s,hs,hd⟩ := hh
  exact full_of_three (occupied_focus ha).1 (occupied_focus hb).1 hs hn
    (fun e => hd.not_gt (e ▸ Binest.det_pos ha)) (fun e => hd.not_gt (e ▸ Binest.det_pos hb))

theorem station (h : occupied f m) : Tests.At f m :=
  ⟨(occupied_focus h).1,Binest.det_pos h,Binest.occ_present h⟩

theorem stations (h : Oval p) (hs : SimpleZeros p.make) (hv : Full p.make)
    (ht : Twins p.make) : ∃m n,Both p m n := by
  obtain ⟨m,n,hm,hn,ha,hb⟩ := Binest.output ht (rectangular p)
  exact ⟨m,n,h,hv,hs,station hm,station hn,ha,hb⟩

theorem Both.source (h : Both p m n) {a : Plane} (he : occupied p.make a) (ht : 0<tr p.make a) : a=m :=
  (h.focus (occupied_focus he).1 (occupied_focus he).2).resolve_right (fun e => h.trace.2.not_gt (e ▸ ht))

structure Charted (f : Coeff) (p : Raw) (m n : Plane) : Prop where
  both : Both p m n
  regular : p.make∈U
  joined : JoinedIn U f (reflect p.make)
  size : sizes p.make m=sizes f 0

theorem charted {x : Dual.Fields 1} (hl : leadingTag x=2) (hv : (Zeros.saddles x).ncard≠0) :
    ∃p m n,Charted x.val p m n := by
  have ha : angularTag x.val=1 := by
    by_contra he;have hg := x.2.2.1;norm_num [sigma,he] at hg
  have htw := Binest.twins_source x.2
  have hf := from_saddle htw hv
  obtain ⟨r,A,t,hr,hA⟩ := Fence.align x.2.1 hl
  have hj := hr.joined hA x.2.1
  have hT := htw.push hr
  have hF := hf.push hr
  let a := act A 0+t
  have ho : occupied r.make a := Binest.moves hr x.2.2.2.2.2.1
  have ht : 0<tr r.make a := by rw [(hr.eigenvalues 0).1,x.2.2.2.1.2];exact zero_lt_one
  have hn : a.2<0 := cw_low (hr.rotation hA x.2.2.2.2.1)
  obtain ⟨ha',hl'⟩ := tags_eq (mk_eq_of_joined hj.joined_subtype)
  have hr' := rectangular r
  have hg : r.g≠0 := right_ne_zero_of_mul (Binest.N_pos hT hj.target_mem hr').ne'
  rcases lt_or_gt_of_ne hg with hg|hg
  swap
  · have h := profile_oval hj.target_mem (hl'.symm.trans hl) (ha'.symm.trans ha) hg
    obtain ⟨m,n,hh⟩ := stations h (simple_of_mem hj.target_mem) hF hT
    rw [hh.source ho ht] at hn
    exact (hn.not_gt hh.hiY).elim
  let p := reverseY r
  have he : p.make=reflect r.make := reversed_make r
  have hp : Oval p := by
    obtain ⟨hq,hc,hd⟩ := Trio.normal hr' hj.target_mem (hl'.symm.trans hl) (ha'.symm.trans ha)
    change 0<r.q at hq
    change r.C<0 at hc
    change r.B^2<4*(1-r.q)*(-r.C) at hd
    have hh := pos_of_mul_pos_left ((sq_nonneg r.B).trans_lt hd) (neg_pos.mpr hc).le
    exact ⟨hq,show r.q<1 by linarith only [hh],show (-r.B)^2+4*(1-r.q)*r.C<0 by linarith only [hd],neg_pos.mpr hg⟩
  have hU : p.make∈U := he.symm ▸ (reflect_U _).mpr hj.target_mem
  have hM := mirror_push r.make
  rw [←he] at hM
  obtain ⟨m,n,hb⟩ := stations hp (simple_of_mem hU) (hF.push hM) (hT.push hM)
  have hm := hb.source (Binest.moves hM ho) ((hM.eigenvalues _).1.symm ▸ ht)
  refine ⟨p,m,n,hb,hU,?_,?_⟩
  · rwa [he,reflect_twice]
  rw [←hm,←hM.sizes_eq]
  exact (hr.sizes_eq 0).symm
end Chambers.Fence.Crowd