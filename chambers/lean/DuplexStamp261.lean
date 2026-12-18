import DuplexTied261

/-! Classification of the actual chambers reached by
simultaneous Hopf detuning. -/
open Set Function
noncomputable section
namespace Chambers.Dual.Tied
open ChamberDoublePlane Chambers.Affine
variable {s : ℝ} {u v : Fields s} {x : Point} {i j : Label}

def identified (u : Fields s) (i : Label) := Access u (examplePoint i)
theorem covers : touches u ↔ ∃ i,identified u i := by
  constructor
  · rintro ⟨x,h,h'⟩
    obtain ⟨i,hx,_⟩ := (classification x).mp h
    exact ⟨i,h'.change hx (location i)⟩
  rintro ⟨i,h⟩
  exact ⟨_,band_subset i (location i),h⟩

theorem label_sign (hu : identified u i) : Dual.sign (picture i)=s := by
  obtain ⟨x,hx,_,_⟩ := concrete i rfl
  exact x.2.2.1.symm.trans ((sigma_joined (hx.join hu)).trans u.2.2.1)
theorem stamp (hu : identified u i) :
    Hopf.row u=(picture i,2,1) ∧ (0<test u ↔ i=none) := by
  obtain ⟨x,hx,he,ht⟩ := concrete i (label_sign hu)
  have hh := Binest.same_component (Access.join hu hx)
  exact ⟨(row_eq hh).trans he,(invariant hh).trans ht⟩

theorem exactly (hu : identified u i) (hv : identified v j) :
    ConnectedComponents.mk u=ConnectedComponents.mk v ↔ i=j := by
  constructor
  · intro he
    obtain ⟨hr,hs⟩ := stamp hu
    obtain ⟨hr',hs'⟩ := stamp hv
    have ht : i=none ↔ j=none := hs.symm.trans ((invariant he).trans hs')
    have hk : Option.isNone i=Option.isNone j := by cases i <;> cases j <;> simp_all
    have ha : picture i=picture j := congrArg (fun p : Profile × ℕ∞ × ℕ∞ => p.1) (hr.symm.trans ((row_eq he).trans hr'))
    exact distinct (Prod.ext ha hk)
  rintro rfl
  exact Binest.same_component (Access.join hu hv)

def tags (s : ℝ) := {i : Label | Dual.sign (picture i)=s}
theorem tags_eq (s : ℝ) : Cardinal.mk (subset s) = Cardinal.mk (tags s) := by
  classical
  have hh (i : tags s) : ∃ x : Fields s, identified x i.val := by
    obtain ⟨x,hx,_,_⟩ := concrete i.val i.property
    exact ⟨x,hx⟩
  choose x hx using hh
  let g : tags s → subset s := fun i => ⟨ConnectedComponents.mk (x i),x i,covers.mpr ⟨i,hx i⟩,rfl⟩
  have ha : Injective g := by
    intro i j he
    exact Subtype.ext ((exactly (hx i) (hx j)).mp (congrArg Subtype.val he))
  have hb : Surjective g := by
    intro c
    obtain ⟨u,hu,he⟩ := c.property
    obtain ⟨i,hi⟩ := covers.mp hu
    let k : tags s := ⟨i,label_sign hi⟩
    exact ⟨k,Subtype.ext (((exactly (hx k) hi).mpr rfl).trans he)⟩
  exact Cardinal.mk_congr (Equiv.ofBijective _ ⟨ha,hb⟩).symm

def list (k : Bool) : Finset Label :=
  if k then {some (.low,true),some (.right,true),some (.left,true),some (.high,true)}
  else {none,some (.low,false),some (.right,false),some (.left,false),some (.high,false)}
theorem tags_list (k : Bool) : tags (if k then -1 else 1)=list k := by
  ext i
  rcases i with _|⟨j,h⟩
  · cases k <;> norm_num [tags,Dual.sign,picture,list]
  cases j <;> cases h <;> cases k <;> norm_num [tags,Dual.sign,picture,list]

theorem five : Cardinal.mk (subset 1)=5 := by
  rw [tags_eq,show tags 1=list false from tags_list false]
  change Cardinal.mk (list false)=5
  simp [Cardinal.mk_fintype,show (list false).card=5 by decide]
theorem four : Cardinal.mk (subset (-1))=4 := by
  rw [tags_eq,show tags (-1)=list true from tags_list true]
  change Cardinal.mk (list true)=4
  simp [Cardinal.mk_fintype,show (list true).card=4 by decide]

theorem eighteen : 2*(Cardinal.mk (subset 1)+Cardinal.mk (subset (-1)))=18 := by
  rw [five,four];norm_num

end Chambers.Dual.Tied
