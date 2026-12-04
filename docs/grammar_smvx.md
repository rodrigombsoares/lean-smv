program :: module_list

module_list ::
    module
  | module_list module

module :: MODULE identifier [ ( identifier_list ) ] [ module_body ]

identifier_list ::
    identifier
  | identifier_list , identifier

module_body ::
    module_element
  | module_body module_element

module_element ::
    VAR var_list
  | DEFINE define_list
  | ASSIGN assign_list
  | SPEC ctl_expr

-- Declarations
var_list ::
    identifier : type_specifier ;
  | var_list identifier : type_specifier ;

type_specifier ::
    boolean
  | module_type_specifier
  | list_definition

list_definition :: [ element_list ]

element_list :: 
  type_specifier
  | element_list , type_specifier

module_type_specifier ::
| identifier ( expr_list )

expr_list ::
    expr
  | expr_list , expr

expr ::
    boolean_constant
  | complex_identifier
  | expr & expr
  | expr xor expr

complex_identifier ::
    identifier
  | complex_identifier . identifier

identifier :: 
  String 
  | list_indexing

list_indexing :: 
  String [ Nat ]

-- Primitive Terminals (Abstracted)
boolean_constant :: TRUE | FALSE

define_list ::
    identifier := expr ;
  | define_list identifier := expr ;

assign_list ::
    assign_decl ;
  | assign_list assign_decl ;

assign_decl ::
    init ( complex_identifier ) := expr
  | next ( complex_identifier ) := expr

-- Specifications
ctl_expr ::
    expr
  | AG ctl_expr
  | AF ctl_expr
